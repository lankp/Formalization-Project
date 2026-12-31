/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Setup/CohenMacaulayBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Cohen–Macaulay schemes are locally Noetherian

## Main results

* `AlgebraicGeometry.IsCohenMacaulay.isLocallyNoetherian`: a Cohen--Macaulay scheme is locally
  Noetherian.

## References

* [Stacks Project, Tag 0F91](https://stacks.math.columbia.edu/tag/0F91)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A Cohen--Macaulay scheme is locally Noetherian. -/
@[stacks 0F91 "local Noetherianity"]
theorem IsCohenMacaulay.isLocallyNoetherian {S : Scheme.{u}} (hS : IsCohenMacaulay S) :
    IsLocallyNoetherian S :=
  (((isCohenMacaulay_tfae_stalk S).out 1 2 rfl rfl).mp hS).1

end AlgebraicGeometry
