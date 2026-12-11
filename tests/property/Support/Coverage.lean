import Hedgehog

/-!
# The minimums of coverage, by the length of a run

A class of a few percent of the cases is absent from a run of a hundred by the draw alone.

So a driver asks its minimums of a run of 1,000 cases or more.

A shorter run counts each class and shows its share.
-/

namespace Support

open Hedgehog

/-- The property with each class counted and no minimum asked. -/
def countOnly (property : Property IO) : Property IO :=
  { property with test := (fun test => do
      test
      modify fun journal => journal.map fun
        | .label name _ covered => .label name 0 covered
        | entry => entry) <$> property.test }

/-- The properties of a run of `cases` cases: as they are from 1,000 on, and counted only below. -/
def minimumsOfLongRuns (cases : Nat) (properties : List (String × Property IO)) :
    List (String × Property IO) :=
  if cases ≥ 1000 then properties
  else properties.map fun (name, property) => (name, countOnly property)

end Support
