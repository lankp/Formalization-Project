/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Reduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# The reduction of a scheme

The reduction `X_red` of a scheme `X` is the closed subscheme of the nilradical ideal sheaf.

## Main definitions

* `AlgebraicGeometry.Scheme.reduction`: the reduction `X_red`.
* `AlgebraicGeometry.Scheme.reductionι`: the closed immersion `X_red ⟶ X`.

## Main results

* `AlgebraicGeometry.Scheme.isReduced_reduction`: `X_red` is reduced.
* `AlgebraicGeometry.Scheme.surjective_reductionι`: `X_red ⟶ X` is surjective.

## References

* [Stacks Project, Tag 01J4](https://stacks.math.columbia.edu/tag/01J4)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The reduction `X_red` of a scheme `X`: the closed subscheme of the nilradical ideal sheaf. -/
@[stacks 01J4 "the reduction X_red of X", ega "I 5.1.3"]
noncomputable def reduction : Scheme.{u} :=
  X.nilradical.subscheme

/-- The closed immersion `X_red ⟶ X`. -/
noncomputable def reductionι : X.reduction ⟶ X :=
  X.nilradical.subschemeι

/-- `X_red ⟶ X` is a closed immersion. -/
instance isClosedImmersion_reductionι : IsClosedImmersion X.reductionι :=
  inferInstanceAs (IsClosedImmersion X.nilradical.subschemeι)

/-- The reduction of a scheme is reduced. -/
@[ega "I 5.1.2" "partial"]
instance isReduced_reduction : IsReduced X.reduction :=
  inferInstanceAs (IsReduced (IdealSheafData.radical (⊥ : X.IdealSheafData)).subscheme)

/-- The image of `X_red ⟶ X` is `X`. -/
@[simp]
theorem range_reductionι : Set.range X.reductionι = Set.univ := by
  change Set.range X.nilradical.subschemeι = Set.univ
  rw [IdealSheafData.range_subschemeι, support_nilradical]
  simp

/-- `X_red ⟶ X` is surjective. -/
theorem surjective_reductionι : Function.Surjective X.reductionι :=
  Set.range_eq_univ.mp X.range_reductionι

end AlgebraicGeometry.Scheme
