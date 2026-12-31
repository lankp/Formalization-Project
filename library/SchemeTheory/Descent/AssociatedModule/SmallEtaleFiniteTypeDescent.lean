/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleFiniteTypeDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffineFiniteTypeSections
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence

/-!
# Modules whose associated module is of finite type

A quasi-coherent module `𝓕` on a scheme `S` is of finite type if its associated module on the small
étale site is.

## Main results

* `AlgebraicGeometry.SmallEtale.module_finite_sections_affineOpen_of_isFiniteTypeOnSite`: the
  sections of `𝓕` over an affine open form a finite module.
* `AlgebraicGeometry.SmallEtale.isFiniteType_of_isFiniteTypeOnSite_associatedModule`: `𝓕` is of
  finite type.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
* [Stacks Project, Tag 08HD](https://stacks.math.columbia.edu/tag/08HD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG

/-- A finite module over `T` is finite over `R` for a surjective ring homomorphism `R ⟶ T`. -/
theorem module_finite_compHom_of_surjective {R T M : Type u} [Ring R] [Ring T]
    [AddCommGroup M] (inst : Module T M) (f : R →+* T) (hf : Function.Surjective f)
    (h : @Module.Finite T M _ _ inst) :
    letI := inst
    @Module.Finite R M _ _ (Module.compHom M f) := by
  let := inst
  let : Module R T := Module.compHom T f
  let : Module R M := Module.compHom M f
  have : IsScalarTower R T M := ⟨fun r t m ↦ mul_smul (f r) t m⟩
  have : Module.Finite R T :=
    .of_surjective (⟨⟨f, map_add f⟩, fun r s ↦ map_mul f r s⟩ : R →ₗ[R] T) hf
  exact Module.Finite.trans T M

end DCAG

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If the associated module of a quasi-coherent module `𝓕` on the small étale site is of finite
type, then the sections of `𝓕` over an affine open form a finite module. -/
theorem module_finite_sections_affineOpen_of_isFiniteTypeOnSite
    (F : S.Modules) (hF : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf) F)
    (hft : _root_.SheafOfModules.IsFiniteTypeOnSite ((associatedModule B S hS).obj F))
    (U : S.Opens) (hU : IsAffineOpen U) :
    Module.Finite Γ(S, U) Γ(F, U) := by
  have hG := isQuasicoherentOnSite_associatedModule_of_isQuasicoherent B S hS F hF
  have haff : SmallEtale.IsAffine B S hS ((opensToSmallEtale B S hS).obj U) := hU
  have hfin := module_finite_sections_affineChartModule_of_isFiniteTypeOnSite B S hS
    ((associatedModule B S hS).obj F) hG hft ⟨(opensToSmallEtale B S hS).obj U, haff⟩
  have hsurj : Function.Surjective ((structureMap B S hS).hom.app (op U)).hom := by
    rw [structureMap_hom_app]
    exact (ConcreteCategory.bijective_of_isIso
      ((forget₂ CommRingCat RingCat.{u}).map (Scheme.Opens.topIso (X := S) U).inv)).2
  have e := (PresheafOfModules.evaluation S.ringCatSheaf.obj (op U)).mapIso
    ((SheafOfModules.forget S.ringCatSheaf).mapIso
      (@asIso _ _ _ _ _ (unitIsoOnQuasicoherent B S hS ⟨F, hF⟩)))
  have key : Module.Finite (S.ringCatSheaf.obj.obj (op U))
      ((PresheafOfModules.evaluation S.ringCatSheaf.obj (op U)).obj
        ((SheafOfModules.forget S.ringCatSheaf).obj
          ((associatedModule B S hS ⋙ restrictModule B S hS).obj F))) :=
    DCAG.module_finite_compHom_of_surjective _
      ((structureMap B S hS).hom.app (op U)).hom hsurj hfin
  exact (Module.Finite.of_surjective (ModuleCat.Hom.hom e.inv)
    (ConcreteCategory.bijective_of_isIso e.inv).2 :
      Module.Finite (S.ringCatSheaf.obj.obj (op U)) (F.val.obj (op U)))

/-- If the associated module of a quasi-coherent module on the small étale site is of finite
type, then the module is of finite type. -/
theorem isFiniteType_of_isFiniteTypeOnSite_associatedModule (F : S.Modules) [F.IsQuasicoherent]
    (hft : _root_.SheafOfModules.IsFiniteTypeOnSite ((associatedModule B S hS).obj F)) :
    _root_.SheafOfModules.IsFiniteType F :=
  DCAG.AlgebraicGeometry.FiniteTypeBridge.isFiniteType_of_finite_sections F fun V ↦
    module_finite_sections_affineOpen_of_isFiniteTypeOnSite B S hS F ‹F.IsQuasicoherent› hft
      V.1 V.2

end AlgebraicGeometry.SmallEtale

end
