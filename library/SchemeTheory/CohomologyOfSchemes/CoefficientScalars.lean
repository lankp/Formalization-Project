/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/CoefficientScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.CohomologyOfSchemes.SerreComputation

/-!
# Coefficients of the cohomology of projective space

The homomorphism `R ⟶ Γ(ℙⁿ_R, 𝒪)` in Serre's computation is that of the structure morphism
`ℙⁿ_R ⟶ Spec R`.  Hence both define the same `R`-module structure on the cohomology of a module on
`ℙⁿ_R`.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.cohomologyOverFieldIsoRestrictScalarsCoeffScalar`: the
  isomorphism of the two cohomology spaces over a field.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar`: the two
  homomorphisms agree. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

namespace DCAG.ProjectiveSpace.Cohomology

/-! ### The two homomorphisms -/

/-- The homomorphism `R ⟶ Γ(ℙⁿ_R, 𝒪)` of the structure morphism is `coeffScalar`, on global
sections. -/
theorem ΓSpecIso_inv_comp_appTop_hom_eq_coeffScalar (R : Type u) [CommRing R] (n : ℕ) :
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (projToSpecCoeff R n).appTop).hom =
      coeffScalar R n :=
  rfl

/-- The homomorphism `R ⟶ Γ(ℙⁿ_R, 𝒪)` of the structure morphism is `coeffScalar`, with the map on
sections over a pair of opens. -/
theorem ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar (R : Type u) [CommRing R] (n : ℕ) :
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (projToSpecCoeff R n).appLE ⊤ ⊤ (by simp)).hom =
      coeffScalar R n := by
  have happ : (projToSpecCoeff R n).appTop = (projToSpecCoeff R n).appLE ⊤ ⊤ (by simp) := by
    simpa [Scheme.Hom.appTop] using
      (Scheme.Hom.app_eq_appLE (f := projToSpecCoeff R n)
        (U := (⊤ : (Spec (CommRingCat.of R)).Opens)))
  refine Eq.trans ?_ (ΓSpecIso_inv_comp_appTop_hom_eq_coeffScalar R n)
  exact congrArg CommRingCat.Hom.hom
    (congrArg (fun g ↦ (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g) happ.symm)

/-- Restriction of scalars along the two homomorphisms agrees. -/
def restrictScalarsAppLEIsoCoeffScalar (R : Type u) [CommRing R] (n : ℕ) :
    ModuleCat.restrictScalars.{u}
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          (projToSpecCoeff R n).appLE ⊤ ⊤ (by simp)).hom ≅
      ModuleCat.restrictScalars.{u} (coeffScalar R n) :=
  ModuleCat.restrictScalarsCongr (ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar R n)

/-! ### Cohomology over a field -/

variable (k : Type u) [Field k] (n : ℕ)

/-- The cohomology over `k` of a module on `ℙⁿ_k` is its cohomology over `Γ(ℙⁿ_k, 𝒪)` with scalars
restricted along `coeffScalar`. -/
def cohomologyOverFieldIsoRestrictScalarsCoeffScalar
    (F : (AlgebraicGeometry.Proj (polyGrading k n)).Modules) (q : ℕ) :
    cohomologyOverField k (projToSpecCoeff k n) F q ≅
      (ModuleCat.restrictScalars.{u} (coeffScalar k n)).obj
        (((DCAG.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading k n))
          ⊤).rightDerived q).obj F) :=
  (restrictScalarsAppLEIsoCoeffScalar k n).app _

end DCAG.ProjectiveSpace.Cohomology
