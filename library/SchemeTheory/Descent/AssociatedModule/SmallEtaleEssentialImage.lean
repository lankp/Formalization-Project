/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleEssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFullyFaithful
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence

/-!
# The associated module of a quasi-coherent module on the small étale site

A module on the small étale site of a scheme `S` with a presentation
`⊕_{i ∈ I₂} 𝒪 ⟶ ⊕_{i ∈ I₁} 𝒪 ⟶ 𝒢 ⟶ 0` is the associated module `𝓕^a` of a quasi-coherent
`𝒪_S`-module `𝓕`. The functor `𝓕 ↦ 𝓕^a` from the quasi-coherent `𝒪_S`-modules to the quasi-coherent
modules on the small étale site is fully faithful.

## Main definitions

* `AlgebraicGeometry.SmallEtale.associatedModuleQcohOnSite`: the functor
  `QCoh(𝒪_S) ⥤ QCoh(S_étale, 𝒪)`.
* `AlgebraicGeometry.SmallEtale.fullyFaithfulAssociatedModuleQcohOnSite`: it is fully faithful.

## Main results

* `AlgebraicGeometry.SmallEtale.exists_isQuasicoherent_iso_associatedModule_of_cokernelFree`: a
  module with a global presentation is the associated module of a quasi-coherent module.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every morphism between the associated modules of two free `𝒪_S`-modules is the associated
morphism of a morphism of free `𝒪_S`-modules. -/
theorem exists_associatedModule_map_free (I₁ I₂ : Type u)
    (α : (associatedModule B S hS).obj (SheafOfModules.free (R := S.ringCatSheaf) I₂) ⟶
      (associatedModule B S hS).obj (SheafOfModules.free (R := S.ringCatSheaf) I₁)) :
    ∃ β : SheafOfModules.free (R := S.ringCatSheaf) I₂ ⟶
        SheafOfModules.free (R := S.ringCatSheaf) I₁,
      (associatedModule B S hS).map β = α :=
  (bijective_associatedModule_map_free B S hS _ I₁).surjective α

/-- The cokernel of a morphism of free modules on the small étale site is the associated module
of a quasi-coherent `𝒪_S`-module. -/
theorem exists_isQuasicoherent_iso_associatedModule_of_cokernelFree {I₁ I₂ : Type u}
    (α : SheafOfModules.free (R := structureSheaf B S hS) I₂ ⟶ SheafOfModules.free I₁)
    {G : SheafOfModules.{u} (structureSheaf B S hS)}
    {π : SheafOfModules.free (R := structureSheaf B S hS) I₁ ⟶ G} (hπ : α ≫ π = 0)
    (hc : IsColimit (CokernelCofork.ofπ π hπ)) :
    ∃ G' : S.Modules, G'.IsQuasicoherent ∧
      Nonempty ((associatedModule B S hS).obj G' ≅ G) := by
  obtain ⟨β, hβ⟩ := exists_associatedModule_map_free B S hS I₁ I₂
    ((SheafOfModules.pullbackObjFreeIso (structureMap B S hS) I₂).hom ≫ α ≫
      (SheafOfModules.pullbackObjFreeIso (structureMap B S hS) I₁).inv)
  exact ⟨cokernel β, DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel
    (X := S) (M := SheafOfModules.free I₂) (N := SheafOfModules.free I₁) β,
    SheafOfModules.nonempty_iso_pullbackObj_cokernel_free (structureMap B S hS) α β hβ hπ hc⟩

/-- The functor `𝓕 ↦ 𝓕^a` from the quasi-coherent `𝒪_S`-modules to the quasi-coherent modules on
the small étale site. -/
noncomputable abbrev associatedModuleQcohOnSite :
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (structureSheaf B S hS)).FullSubcategory :=
  ObjectProperty.lift _ (associatedModuleQcoh B S hS) fun M ↦
    isQuasicoherentOnSite_associatedModule_of_isQuasicoherent B S hS M.obj M.property

/-- The functor `QCoh(𝒪_S) ⥤ QCoh(S_étale, 𝒪)` is fully faithful. -/
noncomputable def fullyFaithfulAssociatedModuleQcohOnSite :
    (associatedModuleQcohOnSite B S hS).FullyFaithful :=
  .ofFullyFaithful _

end AlgebraicGeometry.SmallEtale

end
