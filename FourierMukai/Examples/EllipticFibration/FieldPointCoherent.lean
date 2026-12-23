/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.BoundedCoherent.Reflecting
import FourierMukai.Examples.EllipticFibration.DerivedSplitting
import FourierMukai.Examples.EllipticFibration.ExtUnit
import FourierMukai.Examples.EllipticFibration.SphericalFibre
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedSectionsShiftedHom
import StacksFrontier.AlgebraicGeometry.Spaces.AffineMorphismCohomologyIso
import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentStalkLocalProperties
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeChartSections
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RepresentedAffinePushforwardPerfect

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
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **A coherent module on an affine `U` with `Γ(U, 𝒪)` a field is a finite sum of copies of
`𝒪`** (module docstring). -/
theorem isFiniteSumOf_unit_of_isField (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (hU : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    (M : Space.Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hq : M.IsQuasicoherentOnSite) [SheafOfModules.IsCoherentOnSite M] :
    Spaces.Elliptic.DerivedSplitting.IsFiniteSumOf (SheafOfModules.unit _) M := by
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
  let eL : W ≃ₗ[R] DirectSum (ULift.{u} (Fin d)) fun _ => R :=
    b.equivFun ≪≫ₗ LinearEquiv.funCongrLeft R R Equiv.ulift ≪≫ₗ
      (DirectSum.linearEquivFunOnFintype R (ULift.{u} (Fin d)) fun _ => R).symm
  let eW : W ≅ ∐ fun _ : ULift.{u} (Fin d) => ModuleCat.of R R :=
    eL.toModuleIso ≪≫
      (ModuleCat.coprodIsoDirectSum fun _ : ULift.{u} (Fin d) => ModuleCat.of R R).symm
  have := isIso_representedAffineAssociatedAdjunction_counit_app B S hS M hq
  let eP : M ≅ SheafOfModules.free (ULift.{u} (Fin d)) :=
    (asIso ((representedAffineAssociatedAdjunction B S hS U).counit.app M)).symm ≪≫
      (representedAffineAssociated B S hS U).mapIso eW ≪≫
      representedAffineAssociatedSigmaUnitIso (B := B) (S := S) (hS := hS) (U := U) d
  refine ⟨Fin d, inferInstance, fun i => SheafOfModules.ιFree (ULift.up i) ≫ eP.inv, ⟨?_⟩⟩
  refine Cofan.IsColimit.mk _
    (fun s => eP.hom ≫ Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan _)
      (fun j => s.inj j.down)) (fun s i => ?_) (fun s m hm => ?_)
  · change (SheafOfModules.ιFree (ULift.up i) ≫ eP.inv) ≫ eP.hom ≫ _ = _
    rw [Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    exact Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan _) (fun j => s.inj j.down)
      (ULift.up i)
  · have h : eP.inv ≫ m = Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan _)
        (fun j => s.inj j.down) :=
      Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _) _ _ fun j => by
        rw [Cofan.IsColimit.fac, SheafOfModules.freeCofan_inj]
        exact (Category.assoc _ _ _).symm.trans (hm j.down)
    calc m = eP.hom ≫ eP.inv ≫ m := (Iso.hom_inv_id_assoc eP m).symm
      _ = _ := by rw [h]

variable {B S hS} in
/-- **A coherent module on `Spec k` is a finite sum of copies of `𝒪`**: for a representative
`x : Spec k ⟶ X` of a point of an algebraic space, every coherent module on the small étale site
of `Spec k` (`coh`: quasi-coherent and coherent) is a finite coproduct of copies of the structure
sheaf (`isFiniteSumOf_unit_of_isField` at `U = Spec k`). -/
theorem isFiniteSumOf_unit_of_coh {X : AlgebraicSpaces B S hS} (x : Representative X)
    (M : Space.Modules.{u, u} B S hS x.space.1 x.space.2) (hM : Spaces.coh x.space M) :
    Spaces.Elliptic.DerivedSplitting.IsFiniteSumOf (SheafOfModules.unit _) M := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (x.siteObject B S hS X.1)) :=
    inferInstanceAs (IsAffine (Spec (.of x.carrier)))
  have : SheafOfModules.IsCoherentOnSite M := hM.2
  exact isFiniteSumOf_unit_of_isField B S hS (x.siteObject B S hS X.1)
    (MulEquiv.isField (Field.toIsField x.carrier)
      (Scheme.ΓSpecIso (CommRingCat.of x.carrier)).commRingCatIsoToRingEquiv.toMulEquiv) M hM.1

end RelativeFM.SpacesVerified
