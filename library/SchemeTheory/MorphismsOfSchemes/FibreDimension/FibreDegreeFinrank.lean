/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/FibreDegreeFinrank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldTarget

/-!
# Finite morphisms to the spectrum of a field

## Main results

* `AlgebraicGeometry.module_finite_globalSections_of_isFinite`: for a finite morphism `Z ⟶ Spec R`,
  `Γ(Z, 𝒪_Z)` is a finite `R`-module.
* `AlgebraicGeometry.isFiniteLocallyFreeOfRank_iff_finrank_eq`: a finite morphism `Z ⟶ Spec K` for a
  field `K` is finite locally free of rank `r` if and only if `Γ(Z, 𝒪_Z)` has dimension `r`.

## References

* [Stacks Project, Tag 01WI](https://stacks.math.columbia.edu/tag/01WI)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- For a finite morphism `Z ⟶ Spec R`, `Γ(Z, 𝒪_Z)` is a finite `R`-module. -/
public theorem module_finite_globalSections_of_isFinite {R : CommRingCat.{u}} {Z : Scheme.{u}}
    (p : Z ⟶ Spec R) [IsFinite p] :
    letI := ((Scheme.ΓSpecIso R).inv ≫ p.appTop).hom.toAlgebra
    Module.Finite ↑R ↑Γ(Z, ⊤) :=
  p.finite_appTop.comp (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2)

/-- A finite morphism `Z ⟶ Spec K` for a field `K` is finite locally free of rank `r` if and only if
`Γ(Z, 𝒪_Z)` has dimension `r` over `K`. -/
public theorem isFiniteLocallyFreeOfRank_iff_finrank_eq {K : Type u} [Field K]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K)) [IsFinite p] (r : ℕ) :
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank p r ↔ Module.finrank K ↑Γ(Z, ⊤) = r := by
  let _ : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  have _ : Module.Finite K ↑Γ(Z, ⊤) := module_finite_globalSections_of_isFinite p
  exact (DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_finrank_of_specTarget p r rfl).trans
    (and_iff_right inferInstance)

end AlgebraicGeometry

end
