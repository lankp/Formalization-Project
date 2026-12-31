/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleSectionsComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSite
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf

/-!
# Sections of pullbacks on the small étale site

Let `S` be a scheme of a big étale site and `𝓕` a quasi-coherent `𝒪_S`-module. The assignment
`(f : T ⟶ S) ↦ Γ(T, f^*𝓕)` is a sheaf of modules on the small étale site of `S`. This file
constructs the comparison morphism to it from the pullback of `𝓕` as a presheaf of modules.

## Main definitions

* `AlgebraicGeometry.SmallEtale.sectionsPresheafOfModules`: the presheaf of modules
  `(f : T ⟶ S) ↦ Γ(T, f^*𝓕)`.
* `AlgebraicGeometry.SmallEtale.sectionsUnit`: the pullback of the sections of `𝓕` over an open `U`
  of `S` to the open subscheme `U`.
* `AlgebraicGeometry.SmallEtale.sectionsComparison`: the comparison morphism.
* `AlgebraicGeometry.SmallEtale.associatedModuleSheafificationIso`: the associated module is the
  sheafification of the pullback as a presheaf of modules.

## Main results

* `AlgebraicGeometry.SmallEtale.isIso_sectionsUnit`: the pullback of sections to an open subscheme
  is an isomorphism.
* `AlgebraicGeometry.SmallEtale.isSheaf_sectionsPresheafOfModules`: the presheaf
  `(f : T ⟶ S) ↦ Γ(T, f^*𝓕)` is a sheaf.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 070S](https://stacks.math.columbia.edu/tag/070S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For an `𝒪_S`-module `F`, the presheaf of modules `(f : T ⟶ S) ↦ Γ(T, f^*F)` on the small étale
site of `S`. -/
noncomputable def sectionsPresheafOfModules (F : S.Modules) :
    PresheafOfModules.{u} (structureSheaf B S hS).obj :=
  quasiCoherentSectionsPresheafOfModules S F (toOver B S hS)

/-- The presheaf of abelian groups of `sectionsPresheafOfModules`. -/
@[simp]
theorem sectionsPresheafOfModules_presheaf (F : S.Modules) :
    (sectionsPresheafOfModules B S hS F).presheaf =
      (toOver B S hS).op ⋙ quasiCoherentPresheafFunctor S F :=
  rfl

/-- The pullback of the sections of `F` over an open `U` of `S` to the open subscheme `U`. -/
noncomputable def sectionsUnitApp (F : S.Modules) (U : (S.Opens)ᵒᵖ) :
    ((SheafOfModules.forget S.ringCatSheaf).obj F).obj U ⟶
      ((PresheafOfModules.pushforward.{u} (structureMap B S hS).hom).obj
        (sectionsPresheafOfModules B S hS F)).obj U :=
  ModuleCat.homEquiv.symm {
    toFun := fun a ↦
      pullbackSectionHom U.unop.ι F U.unop ⊤ (Scheme.Opens.top_le_ι_preimage le_rfl) a
    map_add' := fun a b ↦ map_add _ a b
    map_smul' := fun r a ↦ by
      refine (pullbackSectionHom_smul U.unop.ι F U.unop ⊤
        (Scheme.Opens.top_le_ι_preimage le_rfl) r a).trans ?_
      exact congrArg
        (fun s : Γ(U.unop.toScheme, ⊤) ↦ s • pullbackSectionHom U.unop.ι F U.unop ⊤
          (Scheme.Opens.top_le_ι_preimage le_rfl) a)
        (congrArg (fun g : Γ(S, U.unop) ⟶ Γ(U.unop, ⊤) ↦ ConcreteCategory.hom g r)
          (Scheme.Opens.ι_appLE_top U.unop (Scheme.Opens.top_le_ι_preimage le_rfl))) }

/-- The value of `sectionsUnitApp` at a section. -/
@[simp]
theorem sectionsUnitApp_apply (F : S.Modules) (U : (S.Opens)ᵒᵖ)
    (a : ((SheafOfModules.forget S.ringCatSheaf).obj F).obj U) :
    sectionsUnitApp B S hS F U a =
      pullbackSectionHom U.unop.ι F U.unop ⊤ (Scheme.Opens.top_le_ι_preimage le_rfl) a :=
  rfl

/-- The pullback of the sections of `F` over the opens `U` of `S` to the open subschemes `U`, as
a morphism of presheaves of modules on `S`. -/
noncomputable def sectionsUnit (F : S.Modules) :
    (SheafOfModules.forget S.ringCatSheaf).obj F ⟶
      (PresheafOfModules.pushforward.{u} (structureMap B S hS).hom).obj
        (sectionsPresheafOfModules B S hS F) where
  app U := sectionsUnitApp B S hS F U
  naturality {U V} h := by
    ext a
    have hUV : V.unop ≤ U.unop := leOfHom h.unop
    refine Eq.trans (pullbackSectionHom_map (Scheme.Opens.ι V.unop) F U.unop V.unop hUV ⊤
      (Scheme.Opens.top_le_ι_preimage le_rfl) (Scheme.Opens.top_le_ι_preimage hUV) a) ?_
    exact (pullbackSectionsMap_pullbackSectionHom F
      ((toOver B S hS).map ((opensToSmallEtale B S hS).map h.unop))
      U.unop (Scheme.Opens.top_le_ι_preimage le_rfl)
      (Scheme.Opens.top_le_ι_preimage hUV) a).symm

/-- The pullback of the sections of `F` over the opens `U` of `S` to the open subschemes `U` is
an isomorphism. -/
theorem isIso_sectionsUnit (F : S.Modules) :
    IsIso (sectionsUnit B S hS F) := by
  rw [← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf S.ringCatSheaf.obj),
    NatTrans.isIso_iff_isIso_app]
  intro U
  exact isIso_pullbackSectionHom_ι F U.unop

/-- The comparison morphism from the pullback of `F` to the small étale site, as a presheaf of
modules, to the presheaf `(f : T ⟶ S) ↦ Γ(T, f^*F)`. -/
noncomputable def sectionsComparison (F : S.Modules) :
    (PresheafOfModules.pullback.{u} (structureMap B S hS).hom).obj
        ((SheafOfModules.forget S.ringCatSheaf).obj F) ⟶
      sectionsPresheafOfModules B S hS F :=
  ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (structureMap B S hS).hom).homEquiv
    _ _).symm (sectionsUnit B S hS F)

/-- The transpose of the comparison morphism is the pullback of the sections of `F` over the
opens of `S`. -/
theorem unit_comp_map_sectionsComparison (F : S.Modules) :
    (PresheafOfModules.pullbackPushforwardAdjunction.{u} (structureMap B S hS).hom).unit.app
          ((SheafOfModules.forget S.ringCatSheaf).obj F) ≫
        (PresheafOfModules.pushforward.{u} (structureMap B S hS).hom).map
          (sectionsComparison B S hS F) =
      sectionsUnit B S hS F :=
  ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
      (structureMap B S hS).hom).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The identity of the structure sheaf of the small étale site is locally injective. -/
instance isLocallyInjective_id_structureSheaf :
    Presheaf.IsLocallyInjective (topology B S hS) (𝟙 (structureSheaf B S hS).obj) :=
  Presheaf.isLocallyInjective_of_injective _ _ fun _ _ _ h ↦ by exact h

/-- The identity of the structure sheaf of the small étale site is locally surjective. -/
instance isLocallySurjective_id_structureSheaf :
    Presheaf.IsLocallySurjective (topology B S hS) (𝟙 (structureSheaf B S hS).obj) :=
  inferInstance

/-- The map from a presheaf of modules on the small étale site to its sheafification is an
isomorphism if the presheaf is a sheaf. -/
theorem isIso_sheafificationAdjunction_unit_app
    (Q : PresheafOfModules.{u} (structureSheaf B S hS).obj)
    (hQ : Presheaf.IsSheaf (topology B S hS) Q.presheaf) :
    IsIso ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (structureSheaf B S hS).obj)).unit.app Q) := by
  have h1 : IsIso (CategoryTheory.toSheafify (topology B S hS) Q.presheaf) :=
    CategoryTheory.isIso_toSheafify _ hQ
  rw [← isIso_iff_of_reflects_iso _
      (PresheafOfModules.toPresheaf (structureSheaf B S hS).obj),
    PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
  exact h1

/-- For a quasi-coherent `𝒪_S`-module `F`, the presheaf `(f : T ⟶ S) ↦ Γ(T, f^*F)` on the small
étale site of `S` is a sheaf. -/
theorem isSheaf_sectionsPresheafOfModules (F : S.Modules) [F.IsQuasicoherent] :
    Presheaf.IsSheaf (topology B S hS) (sectionsPresheafOfModules B S hS F).presheaf := by
  have htype : Presheaf.IsSheaf (Scheme.fpqcTopology.{u}.over S)
      (quasiCoherentPresheafFunctor S F ⋙ CategoryTheory.forget AddCommGrpCat) :=
    (Presheaf.isSheaf_of_iso_iff (quasiCoherentPresheafIsoPresheafHom F)).mpr
      (isSheaf_presheafHom (Scheme.unitModule S) F)
  rw [sectionsPresheafOfModules_presheaf]
  exact isSheaf_toOver_op_comp B S hS (quasiCoherentPresheafFunctor S F)
    ((isSheaf_iff_isSheaf_of_type _ _).1 htype)

/-- The associated module on the small étale site is the sheafification of the pullback as a
presheaf of modules. -/
noncomputable def associatedModuleSheafificationIso :
    associatedModule B S hS ≅
      SheafOfModules.forget S.ringCatSheaf ⋙
        PresheafOfModules.pullback.{u} (structureMap B S hS).hom ⋙
          PresheafOfModules.sheafification (𝟙 (structureSheaf B S hS).obj) :=
  SheafOfModules.pullbackIso.{u} (structureMap B S hS)

end AlgebraicGeometry.SmallEtale

end
