import Property.Kernels.Common
import EthLib.Cryptography.Kzg

/-!
# The trusted setup of KZG, point by point

The setup is a table of 8,257 points, and a proof reads only a few of the 65 points of `G2`.

Each point is compared with the file of the ceremony that the consensus specifications ship.
-/

open Hedgehog Support EthLib EthLib.Cryptography

namespace KernelsProperty.Setup

/-- Every point of the embedded setup is the point of the ceremony at the same index. -/
def ceremony (oracle : Oracle) : Property IO := propertyM do
  pure do
    let same (part : String) (table : Array String) : TestT IO Unit := do
      let want := words (← oracle.ask ["setup", part])
      table.size === want.length
      for (i, (got, want)) in (table.toList.zip want).zipIdx.map (fun (x, i) => (i, x)) do
        if got != want then failWith s!"{part}[{i}] is {got} and the ceremony has {want}"
    same "g1_lagrange" Kzg.TrustedSetupData.g1LagrangeHex
    same "g1_monomial" Kzg.TrustedSetupData.g1MonomialHex
    same "g2_monomial" Kzg.TrustedSetupData.g2MonomialHex

/-- The decoded setup holds the points of its text, the Lagrange points in bit-reversed order.

The Lagrange points sum to the generator, since the Lagrange polynomials sum to one.

The first monomial point of each group is its generator. -/
def decoded : Property IO := propertyM do
  let picks ← forAll (Gen.list (.singleton 24) (Gen.frequency [
    (1, Gen.element [0, 1, 2, 4095, 4094, 2048, 2047]), (2, Gen.nat (.constant 0 4095))]))
  pure do
    match Kzg.TrustedSetup.ofHex with
    | .error _ => failWith "the embedded setup does not decode"
    | .ok setup =>
      let hexOf {n : Nat} (v : Vector UInt8 n) : String := hex ⟨v.toArray⟩
      for i in picks do
        -- Bit `b` of the index moves to bit `11 - b`.
        let j := (List.range 12).foldl (fun acc b => acc * 2 + i / 2 ^ b % 2) 0
        hexOf (Bls.G1.compress setup.g1LagrangeBrp[i]!) === Kzg.TrustedSetupData.g1LagrangeHex[j]!
        hexOf (Bls.G1.compress setup.g1Monomial[i]!) === Kzg.TrustedSetupData.g1MonomialHex[i]!
      for i in List.range 65 do
        hexOf (Bls.G2.compress setup.g2Monomial[i]!) === Kzg.TrustedSetupData.g2MonomialHex[i]!
      let sum := setup.g1LagrangeBrp.foldl (· + ·) (Bls.G1.zero : Bls.G1)
      hexOf (Bls.G1.compress sum) === hexOf (Bls.G1.compress (Bls.G1.generator : Bls.G1))
      hexOf (Bls.G1.compress setup.g1Monomial[0]!) ===
        hexOf (Bls.G1.compress (Bls.G1.generator : Bls.G1))
      hexOf (Bls.G2.compress setup.g2Monomial[0]!) ===
        hexOf (Bls.G2.compress (Bls.G2.generator : Bls.G2))

end KernelsProperty.Setup
