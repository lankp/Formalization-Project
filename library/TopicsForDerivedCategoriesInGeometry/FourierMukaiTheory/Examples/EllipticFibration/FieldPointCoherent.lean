/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffinePushforwardPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedSectionsShiftedHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedPerfect
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.FieldObjectDivision
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.Reflecting
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.DerivedSplitting
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.ExtUnit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.SphericalFibre

/-!
# Coherent modules on the spectrum of a field

For GL26 §11, proof of **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`): a coherent
module `M` on the small étale site of `Spec k` (a representative of a point of an algebraic space)
is a finite direct sum of copies of `𝒪`.  Under the equivalence of Stacks 03DX with 01I7
(AxiomMath's `representedAffineAssociatedAdjunction`, whose counit is invertible on quasi-coherent
modules), `M` is the associated module of its sections `Γ(M)`, a finite-dimensional `k`-vector
space (AxiomMath's `moduleFinite_representedAffineSections` from the finiteness of the sections of
a coherent module on an affine chart, `module_finite_sections_of_isFiniteTypeOnSite`); a basis
gives `Γ(M) ≅ k^d`, and the associated module of `k^d` is the free module `𝒪^{⊕ d}` (AxiomMath's
`representedAffineAssociatedSigmaUnitIso`).

## Main results

* `isFiniteSumOf_unit_of_isField`: a coherent module on an affine `U` with `Γ(U, 𝒪)` a field is a
  finite sum of copies of `𝒪`.
* `isFiniteSumOf_unit_of_coh`: a coherent module on `Spec k` is a finite sum of copies of `𝒪`.

## References

* [GL26] Theorem 1.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 03DX.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic


open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **A coherent module on an affine `U` with `Γ(U, 𝒪)` a field is a finite sum of copies of
`𝒪`**. -/
theorem isFiniteSumOf_unit_of_isField (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (hU : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    (M : Space.Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hq : M.IsQuasicoherentOnSite) [SheafOfModules.IsCoherentOnSite M] :
    Examples.Elliptic.DerivedSplitting.IsFiniteSumOf (SheafOfModules.unit _) M := by
  let _ : Field Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) := hU.toField
  let R := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  have hTa : IsAffineChart B S hS (yoneda.obj U) (idEtaleChart B S hS U) :=
    (inferInstance : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
  have hMT := module_finite_sections_of_isFiniteTypeOnSite M hq
    (isFiniteTypeOnSite_of_isCoherentOnSite B S hS
      ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ M) (idEtaleChart B S hS U) hTa
  have := moduleFinite_representedAffineSections B S hS U M hq _
    (isTerminalIdEtaleChart B S hS U) hTa hMT
  let W := (representedAffineSections B S hS U).obj M
  let d := Module.finrank R W
  let b := Module.finBasis R W
  let eL : W ≃ₗ[R] DirectSum (ULift.{u} (Fin d)) fun _ ↦ R :=
    b.equivFun ≪≫ₗ LinearEquiv.funCongrLeft R R Equiv.ulift ≪≫ₗ
      (DirectSum.linearEquivFunOnFintype R (ULift.{u} (Fin d)) fun _ ↦ R).symm
  let eW : W ≅ ∐ fun _ : ULift.{u} (Fin d) ↦ ModuleCat.of R R :=
    eL.toModuleIso ≪≫
      (ModuleCat.coprodIsoDirectSum fun _ : ULift.{u} (Fin d) ↦ ModuleCat.of R R).symm
  have := isIso_representedAffineAssociatedAdjunction_counit_app B S hS M hq
  let eP : M ≅ SheafOfModules.free (ULift.{u} (Fin d)) :=
    (asIso ((representedAffineAssociatedAdjunction B S hS U).counit.app M)).symm ≪≫
      (representedAffineAssociated B S hS U).mapIso eW ≪≫
      representedAffineAssociatedSigmaUnitIso (B := B) (S := S) (hS := hS) (U := U) d
  exact (Examples.Elliptic.DerivedSplitting.IsFiniteSumOf.of_isColimit
    (SheafOfModules.isColimitFreeCofan (ULift.{u} (Fin d)))).of_iso eP.symm

variable {B S hS} in
/-- **A coherent module on `Spec k` is a finite sum of copies of `𝒪`**: for a representative
`x : Spec k ⟶ X` of a point of an algebraic space, every coherent module on the small étale site
of `Spec k` (`coh`: quasi-coherent and coherent) is a finite coproduct of copies of the structure
sheaf (`isFiniteSumOf_unit_of_isField` at `U = Spec k`). -/
theorem isFiniteSumOf_unit_of_coh {X : AlgebraicSpaces B S hS} (x : Representative X)
    (M : Space.Modules.{u, u} B S hS x.space.1 x.space.2) (hM : AlgebraicSpace.coh x.space M) :
    Examples.Elliptic.DerivedSplitting.IsFiniteSumOf (SheafOfModules.unit _) M := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (x.siteObject B S hS X.1)) :=
    isAffine_toScheme_obj_siteObject B S hS x
  have : SheafOfModules.IsCoherentOnSite M := (coh_iff.1 hM).2
  exact isFiniteSumOf_unit_of_isField B S hS (x.siteObject B S hS X.1)
    (AlgebraicGeometry.isField_sections_of_isoSpecField x.carrier (Iso.refl _)) M (coh_iff.1 hM).1

end DCAG.Examples.Elliptic
