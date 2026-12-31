/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/UniversallyCatenary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UniversallyCatenary
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local

/-!
# Schemes with a dualizing complex are universally catenary

A locally Noetherian scheme with a dualizing complex is universally catenary.

## Main results

* `DCAG.Duality.isUniversallyCatenary_of_isDualizingComplex`: the statement, a part of [Stacks, Tag
  0AWF].

## References

* [Stacks Project, Tag 0AWF](https://stacks.math.columbia.edu/tag/0AWF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe w u

namespace DCAG.Duality

/-- A locally Noetherian scheme with a dualizing complex is universally catenary. -/
theorem isUniversallyCatenary_of_isDualizingComplex {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) :
    AlgebraicGeometry.Scheme.IsUniversallyCatenary X := by
  refine (Scheme.isUniversallyCatenary_iff_forall_affineOpens X).mpr fun U ↦ ?_
  have _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨ω, hω, -⟩ := hK (U : X.Opens) U.property
  exact Dualizing.isUniversallyCatenary_of_isDualizingComplex hω

end DCAG.Duality
