/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedPushforward/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.ToposThickening.RestrictScalarsEssentialImage
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic

/-!
# Direct images along closed immersions of modules on `X` that the ideal annihilates

## Main definitions

* `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.fullyFaithfulModulePushforward`:
  the direct image of modules along a closed immersion of ringed spaces is fully faithful.
* `DCAG.ClosedImmersion.fullyFaithfulPushforward`: the direct image of modules along a closed
  immersion of schemes is fully faithful.

## Main results

* `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.modulePushforward_essImage_iff`:
  a module on `X` is a direct image from `Z` if and only if the ideal of `Z` annihilates it.
* `DCAG.ClosedImmersion.pushforward_essImage_iff`: a module on a scheme `X` is a direct image from
  the closed subscheme `Z` if and only if the ideal of `Z` annihilates it.
* `DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero`: if the ideal of `Z` annihilates `M`, then
  `M ⟶ i_* i^* M` is an isomorphism.
* `DCAG.ClosedImmersion.epi_unit_app`: the morphism `M ⟶ i_* i^* M` of a closed immersion is an
  epimorphism.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The morphism `𝒪_X ⟶ i_* 𝒪_Z` is locally surjective. -/
theorem structureSheafHom_isLocallySurjective :
    Sheaf.IsLocallySurjective (structureSheafHom S.i) := by
  have h0 : Presheaf.IsLocallySurjective (Opens.grothendieckTopology S.X.carrier)
      (((AlgebraicGeometry.SheafedSpace.forgetToPresheafedSpace
        (C := CommRingCat)).map S.i).c) := S.isLocallySurjective
  have h1 := (Presheaf.isLocallySurjective_iff_whisker_forget _ _).1 h0
  exact (Presheaf.isLocallySurjective_iff_whisker_forget _ _).2 h1

/-- The counit of the adjunction of `i⁻¹` on open sets is an isomorphism. -/
theorem isIso_opensAdjunction_counit (V : Opens S.Z) :
    IsIso (S.opensAdjunction.counit.app V) :=
  ⟨eqToHom (S.opensMap_opensFunctor_obj V).symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The unit of the adjunction of the direct image of presheaves is an isomorphism. -/
theorem isIso_descendPresheafAdjunction_unit :
    IsIso S.descendPresheafAdjunction.{u, u}.unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  have : IsIso ((PresheafOfModules.toPresheaf (structureSheafRing S.Z).obj).map
      (S.descendPresheafAdjunction.unit.app N)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    rw [show ((PresheafOfModules.toPresheaf _).map
        (S.descendPresheafAdjunction.unit.app N)).app V =
        N.presheaf.map (S.opensAdjunction.counit.app V.unop).op from rfl]
    have := S.isIso_opensAdjunction_counit V.unop
    exact inferInstanceAs (IsIso
      (N.presheaf.mapIso (asIso (S.opensAdjunction.counit.app V.unop)).op).hom)
  exact isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf (structureSheafRing S.Z).obj)

/-- The direct image of presheaves of modules over `i_* 𝒪_Z` is fully faithful. -/
noncomputable def fullyFaithfulPushPresheaf : S.pushPresheaf.{u, u}.FullyFaithful :=
  have := S.isIso_descendPresheafAdjunction_unit
  Adjunction.fullyFaithfulLOfIsIsoUnit S.descendPresheafAdjunction

/-- The direct image of sheaves of modules over `i_* 𝒪_Z` is fully faithful. -/
noncomputable def fullyFaithfulModulePushforwardPushedRing :
    S.modulePushforwardPushedRing.{u, u}.FullyFaithful := by
  have h := S.fullyFaithfulPushPresheaf
  have := h.full
  have := h.faithful
  have hc : (S.modulePushforwardPushedRing.{u, u} ⋙
      SheafOfModules.forget S.pushedRingSheaf).Faithful :=
    inferInstanceAs (SheafOfModules.forget (structureSheafRing S.Z) ⋙ S.pushPresheaf).Faithful
  have hcf : (S.modulePushforwardPushedRing.{u, u} ⋙
      SheafOfModules.forget S.pushedRingSheaf).Full :=
    inferInstanceAs (SheafOfModules.forget (structureSheafRing S.Z) ⋙ S.pushPresheaf).Full
  have := Functor.Faithful.of_comp S.modulePushforwardPushedRing.{u, u}
    (SheafOfModules.forget S.pushedRingSheaf)
  have := Functor.Full.of_comp_faithful S.modulePushforwardPushedRing.{u, u}
    (SheafOfModules.forget S.pushedRingSheaf)
  exact .ofFullyFaithful _

/-- The direct image of sheaves of modules over `i_* 𝒪_Z` is essentially surjective. -/
instance essSurj_modulePushforwardPushedRing : S.modulePushforwardPushedRing.{u, u}.EssSurj where
  mem_essImage M := ⟨S.moduleDescend.obj M, ⟨S.moduleDescendCompPushforwardIso.app M⟩⟩

/-- The direct image of modules is fully faithful, as a composition of two such functors. -/
private noncomputable def fullyFaithfulModulePushforwardAux :
    (modulePushforward S.i).FullyFaithful :=
  have := S.structureSheafHom_isLocallySurjective
  S.fullyFaithfulModulePushforwardPushedRing.comp
    (DCAG.SheafOfModules.ChangeOfRings.fullyFaithfulOfIsLocallySurjective
      (structureSheafHom S.i))

/-- The direct image of modules is faithful. -/
theorem faithful_modulePushforward : (modulePushforward S.i).Faithful :=
  S.fullyFaithfulModulePushforwardAux.faithful

/-- The direct image of modules is full. -/
theorem full_modulePushforward : (modulePushforward S.i).Full :=
  S.fullyFaithfulModulePushforwardAux.full

/-- The direct image of modules along a closed immersion of ringed spaces is fully faithful. -/
@[stacks 08KS "full faithfulness"]
noncomputable def fullyFaithfulModulePushforward : (modulePushforward S.i).FullyFaithful :=
  have := S.full_modulePushforward
  have := S.faithful_modulePushforward
  .ofFullyFaithful _

/-- A module on `X` is a direct image from `Z` if and only if the ideal of `Z` annihilates it. -/
@[stacks 08KS "the essential image"]
theorem modulePushforward_essImage_iff (M : SheafOfModules.{u} (structureSheafRing S.X)) :
    (modulePushforward S.i).essImage M ↔
      ∀ (U : Opens S.X) (a : (structureSheafRing S.X).obj.obj (op U)), a ∈ S.kernelIdeal U →
        ∀ m : M.val.obj (op U), a • m = 0 := by
  have := S.structureSheafHom_isLocallySurjective
  rw [show (modulePushforward S.i).essImage M ↔ _ from
    Iff.of_eq (congrFun (Functor.essImage_comp_of_essSurj
      (F := S.modulePushforwardPushedRing.{u, u})
      (G := SheafOfModules.restrictScalars (structureSheafHom S.i))) M)]
  refine (Deformation.ToposThickening.essImage_restrictScalars_iff
    (structureSheafHom S.i) M).trans ?_
  exact ⟨fun h U a ha m ↦ h (op U) a ha m, fun h U a ha m ↦ h U.unop a ha m⟩

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

namespace DCAG.ClosedImmersion

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

variable [AlgebraicGeometry.IsClosedImmersion i]

/-- The direct image of modules along a closed immersion of schemes is faithful. -/
theorem faithful_pushforward : (Scheme.Modules.pushforward i).Faithful :=
  (closedQuotientOfClosedImmersion i).faithful_modulePushforward

/-- The direct image of modules along a closed immersion of schemes is full. -/
theorem full_pushforward : (Scheme.Modules.pushforward i).Full :=
  (closedQuotientOfClosedImmersion i).full_modulePushforward

/-- The direct image of modules along a closed immersion of schemes is fully faithful. -/
noncomputable def fullyFaithfulPushforward : (Scheme.Modules.pushforward i).FullyFaithful :=
  (closedQuotientOfClosedImmersion i).fullyFaithfulModulePushforward

/-- A module on a scheme `X` is a direct image from the closed subscheme `Z` if and only if the
ideal of `Z` annihilates it. -/
theorem pushforward_essImage_iff (M : X.Modules) :
    (Scheme.Modules.pushforward i).essImage M ↔
      ∀ (U : X.Opens) (a : Γ(X, U)), (i.app U).hom a = 0 → ∀ m : Γ(M, U), a • m = 0 :=
  (closedQuotientOfClosedImmersion i).modulePushforward_essImage_iff M

/-- If the ideal of `Z` annihilates `M`, then `M ⟶ i_* i^* M` is an isomorphism. -/
theorem isIso_unit_app_of_smul_eq_zero (M : X.Modules)
    (h : ∀ (U : X.Opens) (a : Γ(X, U)), (i.app U).hom a = 0 → ∀ m : Γ(M, U), a • m = 0) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) := by
  have := faithful_pushforward i
  have := full_pushforward i
  exact (Adjunction.isIso_unit_app_iff_mem_essImage
    (Scheme.Modules.pullbackPushforwardAdjunction i)).mpr
      ((pushforward_essImage_iff i M).mpr h)

/-- The kernel of `𝒪_X ⟶ i_* 𝒪_Z` annihilates the image of `M ⟶ i_* i^* M`. -/
private theorem smul_image_unit_app_eq_zero (M : X.Modules) (U : X.Opens) (a : Γ(X, U))
    (ha : (i.app U).hom a = 0)
    (m : Γ(Abelian.image ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M), U)) :
    a • m = 0 := by
  refine DCAG.AlgebraicGeometry.CardinalGeneration.injective_app_of_mono
    (Abelian.image.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M)) U ?_
  rw [Scheme.Modules.Hom.app_smul, map_zero]
  exact (pushforward_essImage_iff i _).mp
    ((Scheme.Modules.pushforward i).obj_mem_essImage ((Scheme.Modules.pullback i).obj M)) U a ha _

/-- The morphism `M ⟶ i_* i^* M` of a closed immersion is an epimorphism. -/
theorem epi_unit_app (M : X.Modules) :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) := by
  have hfull := full_pushforward i
  obtain ⟨E₀, ⟨iso⟩⟩ := (pushforward_essImage_iff i _).mpr (smul_image_unit_app_eq_zero i M)
  obtain ⟨e₀, he₀⟩ := (Scheme.Modules.pushforward i).map_surjective
    (iso.hom ≫ Abelian.image.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M))
  obtain ⟨p₀, hp₀⟩ := ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv M E₀).surjective
    (Abelian.factorThruImage ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) ≫
      iso.inv)
  rw [Adjunction.homEquiv_unit] at hp₀
  have key : (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M ≫
      (Scheme.Modules.pushforward i).map (p₀ ≫ e₀) =
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M := by
    rw [Functor.map_comp, ← Category.assoc, hp₀, he₀, Category.assoc, Iso.inv_hom_id_assoc]
    exact Abelian.image.fac _
  have hid : p₀ ≫ e₀ = 𝟙 _ :=
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv M _).injective (by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, key,
        CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm)
  have hfac : ((Scheme.Modules.pushforward i).map p₀ ≫ iso.hom) ≫
      Abelian.image.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) = 𝟙 _ := by
    rw [Category.assoc, ← he₀, ← Functor.map_comp, hid, CategoryTheory.Functor.map_id]
  have : Epi (Abelian.image.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M)) :=
    epi_of_epi_fac hfac
  rw [← Abelian.image.fac ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M)]
  exact epi_comp _ _

end DCAG.ClosedImmersion

end
