import Property.Kernels.Common
import EthLib.Cryptography.Montgomery.Fin
import EthLib.Cryptography.Secp256k1.Field
import EthLib.Cryptography.Secp256r1.Curve
import EthLib.Cryptography.AltBn128.Curve
import EthLib.Cryptography.Bls.Fp
import EthLib.Cryptography.Bls.Fr

/-!
# Montgomery arithmetic at the moduli of EthLib

`Cryptography/Montgomery.lean` is written once for a modulus that brings its own product.

The modulus also brings its sum and its difference, each with its law on the integers.

EthLib has two such moduli: `Fr` and `Fp` of BLS12-381, on words of 64 bits.

The answer is arithmetic on `Nat`.
-/

open Hedgehog Support EthLib EthLib.Cryptography
open EthLib.Cryptography.Montgomery (Words Limbs Modulus)

namespace KernelsProperty.Mont

/-- The model: the modulus and the integer below it that the accumulator stands for. -/
structure Field where
  p : Nat
  acc : Nat
  deriving Repr

/-- What the accumulator can be asked. -/
inductive Op where
  | mul (x : Nat)
  | sqr
  | add (x : Nat)
  | sub (x : Nat)
  | subFrom (x : Nat)
  | neg
  | inv
  | pow (e : Nat)
  | powLimbs (e : Nat)
  /-- Out of Montgomery form and in again. -/
  | trip
  /-- To bytes, and read back behind `before` other bytes. -/
  | bytes (before : Nat)
  /-- To `Fin p` and back. -/
  | fin
  deriving Repr, BEq

/-- The Montgomery form of an integer: `x R mod p`. -/
def form (n p x : Nat) : Nat := x % p * (2 ^ (32 * n) % p) % p

/-- The integer whose Montgomery form is `f mod p`. -/
def ofForm (n p f : Nat) : Nat := f % p * modInv p (2 ^ (32 * n) % p) % p

/-- Whether the final subtraction of the Montgomery product of two forms fires.

The rows add `m p` with `m = a b (-p⁻¹) mod R`, and end at `(a b + m p) / R`.

The subtraction fires when that is `p` or more, whatever the width of a word. -/
def finalSubtraction (n p a b : Nat) : Bool :=
  let R := 2 ^ (32 * n)
  let m := a * b % R * ((R - modInv R (p % R)) % R) % R
  (a * b + m * p) / R ≥ p

/-- A form `b` for which the product with the form `a` ends at `p` or more, if one is found.

The rows add `m p` with `m = a b (-p⁻¹) mod R`, and end at `(a b + m p) / R`.

That is `p` or more exactly when `m ≥ R - a b / p`, so `m` is aimed just below `R`.

With `a = 2^k a'`, `m` is a multiple of `2^k`, and `b` is solved from `m = R - 2^k (1 + d)`.

Each candidate is checked on the rows themselves, so a miss costs only a draw. -/
def firingForm (n p a start : Nat) : Option Nat :=
  if a == 0 then none else
  let R := 2 ^ (32 * n)
  let k := (List.range (32 * n)).find? (fun i => a / 2 ^ i % 2 == 1) |>.getD 0
  let R' := R / 2 ^ k
  let negInv := (R' - modInv R' (p % R')) % R'
  let unit := modInv R' (a / 2 ^ k * negInv % R')
  (List.range 96).findSome? fun i =>
    let d := start + i
    let b := (R' + R' - 1 - d % R') % R' * unit % R'
    if b < p && finalSubtraction n p a b then some b else none

/-- An operand: by its integer, or by its Montgomery form, which is what the limbs hold.

Some forms are chosen against the form of the accumulator, so that a sum lands on `p` or `R`. -/
def genOperand (n : Nat) (s : Field) : Gen Nat :=
  let R := 2 ^ (32 * n)
  let mine := form n s.p s.acc
  Gen.frequency [
    (2, genAround 0 R), (2, genAround s.p R), (1, pure s.acc),
    (3, ofForm n s.p <$> genLimbs n),
    (2, (fun d => ofForm n s.p (s.p - 1 - d % s.p)) <$> Gen.nat (.exponential 0 (s.p - 1))),
    -- The two forms sum to `p - 1`, `p` or `p + 1`: the reduction of a sum is at its edge.
    (2, (fun d => ofForm n s.p (2 * s.p + d - 1 - mine)) <$> Gen.nat (.constant 0 2)),
    -- The two forms are equal or one apart: the borrow of a difference is at its edge.
    (2, (fun d => ofForm n s.p (mine + s.p + d - 1)) <$> Gen.nat (.constant 0 2)),
    (3, Gen.nat (.constant 0 (R - 1)))]

/-- The accumulator against arithmetic on `Nat` mod `p`. -/
def model (n : Nat) (genP : Gen Nat) : Model Field Op where
  initState := do
    let p ← genP
    let acc ← genNear p (32 * n)
    pure ⟨p, acc % p⟩
  transitions s :=
    let operand := genOperand n s
    -- An operand whose product with the accumulator makes the final subtraction fire.
    let firing := (fun (d, other) =>
      match firingForm n s.p (form n s.p s.acc) d with
      | some b => ofForm n s.p b
      | none => other) <$> Gen.zip (Gen.nat (.constant 0 200)) operand
    Gen.frequency [
      (3, Op.mul <$> operand), (3, Op.mul <$> firing), (2, pure .sqr),
      (4, Op.add <$> operand), (4, Op.sub <$> operand),
      (2, Op.subFrom <$> operand), (1, pure .neg), (1, pure .inv),
      (1, Op.pow <$> Gen.frequency [(1, Gen.nat (.linear 0 5)), (1, genNear s.p (32 * n))]),
      (1, Op.powLimbs <$> Gen.frequency [(1, Gen.nat (.linear 0 5)), (2, genLimbs n),
        (1, genNear s.p (32 * n))]),
      (1, pure .trip), (1, Op.bytes <$> Gen.nat (.linear 0 5)), (1, pure .fin)]
  apply s
    | .mul x => { s with acc := s.acc * x % s.p }
    | .sqr => { s with acc := s.acc * s.acc % s.p }
    | .add x => { s with acc := (s.acc + x) % s.p }
    | .sub x => { s with acc := (s.acc + s.p - x % s.p) % s.p }
    | .subFrom x => { s with acc := (x % s.p + s.p - s.acc) % s.p }
    | .neg => { s with acc := (s.p - s.acc) % s.p }
    -- The inverse is the coefficient of the extended Euclidean algorithm, for any modulus.
    | .inv => { s with acc := modInv s.p s.acc }
    | .pow e => { s with acc := modPow s.p s.acc e }
    | .powLimbs e => { s with acc := modPow s.p s.acc (e % 2 ^ (32 * n)) }
    | .trip | .bytes _ | .fin => s

/-- The system: a modulus and an element in its Montgomery form. -/
structure Sut (n : Nat) [Words n] [Limbs n] where
  M : Modulus n
  x : Montgomery M

/-- The accumulator in Montgomery limbs, at the modulus that `pick` gives for the model's `p`. -/
@[nospecialize, noinline]
def machine (n : Nat) [Words n] [Limbs n] (genP : Gen Nat) (pick : Nat → Option (Modulus n)) :
    StateMachine Field Op (Sut n) IO where
  toModel := model n genP
  initSut s :=
    match pick s.p with
    | some M => pure ⟨M, Montgomery.ofNat s.acc⟩
    | none => throw (IO.userError s!"no Montgomery constants for {s.p}")
  applySut sut before _ t := do
    let ⟨M, x⟩ := sut
    let p := before.p
    let R := 2 ^ (32 * n)
    let mine := form n p before.acc
    let next : Montgomery M ← match t with
      | .mul y => do
        let fired := finalSubtraction n p mine (form n p y)
        classify "mul: the final subtraction fired" fired
        classify "mul: the final subtraction did not fire" (!fired)
        pure (x * Montgomery.ofNat y)
      | .sqr => do
        classify "sqr: the final subtraction fired" (finalSubtraction n p mine mine)
        (Montgomery.pow x 2).toNat === (x * x).toNat
        pure (x * x)
      | .add y => do
        let sum := mine + form n p y
        classify "add: the sum of the forms is p or more" (sum ≥ p)
        classify "add: the sum of the forms is exactly p" (sum == p)
        classify "add: the sum of the forms is below p" (sum < p)
        classify "add: the sum of the forms is R or more" (sum ≥ R)
        pure (x + Montgomery.ofNat y)
      | .sub y => do
        classify "sub: the difference of the forms borrows" (mine < form n p y)
        classify "sub: the forms are equal" (mine == form n p y)
        pure (x - Montgomery.ofNat y)
      | .subFrom y => do
        classify "sub: the difference of the forms borrows" (form n p y < mine)
        pure (Montgomery.ofNat y - x)
      | .neg => do
        classify "neg: of zero" (before.acc == 0)
        pure (-x)
      | .inv => do
        classify "inv: of zero" (before.acc == 0)
        classify "inv: of an element with no inverse" (Nat.gcd before.acc p != 1)
        -- A candidate is right when its product with the integer of the limbs is one.
        match M.invCandidate x.limbs with
        | some c =>
          let right := Limbs.val c * mine % p == 1 % p
          classify "inv: the candidate of the modulus is right" right
          classify "inv: the candidate of the modulus is wrong, so Euclid answers" (!right)
        | none => classify "inv: the modulus gives no candidate" true
        let y := Montgomery.inv x
        -- Euclid gives `s` with `s a = gcd(a, p) mod p`, and the gcd of an inverse is one.
        (x * y).toNat === Nat.gcd before.acc p % p
        pure y
      | .pow e => pure (Montgomery.pow x e)
      | .powLimbs e => pure (Montgomery.powLimbs x (Limbs.ofNat e))
      | .trip => pure (Montgomery.ofNat x.toNat)
      | .bytes k => do
        let bytes := ByteArray.mk (Array.replicate k 0xff) ++ Montgomery.toBytesBE x
        beNat (Montgomery.toBytesBE x) === before.acc
        match Montgomery.ofBytesBE (M := M) bytes k with
        | some y => pure y
        | none => failWith "the bytes of an element do not read back"
      | .fin => pure (Montgomery.ofFin (Montgomery.toFin x))
    pure ⟨M, next⟩
  invariants sut s := do
    sut.x.toNat === s.acc
    -- The limbs hold the one form below `p`.
    Limbs.val sut.x.limbs === form n s.p s.acc
    ensure ((sut.x == Montgomery.ofNat s.acc)) "the form is not the form of the integer"

/-- Minimum shares of the rare branches of a machine, for runs of 500 sequences or more. -/
def covered (cases : Nat) (p : Property IO) : Property IO :=
  withMinimums cases [
    (15, "mul: the final subtraction fired"), (20, "mul: the final subtraction did not fire"),
    (15, "add: the sum of the forms is p or more"), (2, "add: the sum of the forms is exactly p"),
    (20, "sub: the difference of the forms borrows")] p

/-- Bytes at an offset read as the number of the `4 n` bytes from there, below `p` only.

Bytes past the end read as zero. -/
@[nospecialize, noinline]
def bytes (n : Nat) [Words n] [Limbs n] (M : Modulus n) : Property IO := pureIO do
  let p := M.p
  let a ← forAll (Gen.frequency [(3, genAround p (2 ^ (32 * n))), (2, genNear p (32 * n))])
  let (before, cut) ← forAll (Gen.zip (Gen.nat (.linear 0 5)) (Gen.frequency [
    (2, pure (4 * n)), (1, Gen.nat (.constant 0 (4 * n + 2)))]))
  let bytes := (ByteArray.mk (Array.replicate before 0xff) ++ beBytes (4 * n) a).extract 0
    (before + cut)
  let value := beNat (bytes.extract before (before + 4 * n)) * 256 ^ (4 * n - min cut (4 * n))
  classify "the number is below p" (value < p)
  classify "the number is p" (value == p)
  classify "the number is above p" (value > p)
  classify "the bytes end early" (cut < 4 * n)
  let read : Option (Montgomery M) := Montgomery.ofBytesBE bytes before
  read.map (·.toNat) === (if value < p then some value else none)

end KernelsProperty.Mont
