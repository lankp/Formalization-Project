/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleFlatInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.FlatMorphisms.UliftTransport
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffineImageCover
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleImageSections

/-!
# Flatness of the small étale site over the small Zariski site

Let `S` be a scheme of a big étale site and `ε` the morphism of ringed sites from the small étale
site of `S` to its small Zariski site. The structure map `ε⁻¹𝒪_{S_Zar} ⟶ 𝒪_{S_étale}` is flat.

Flatness is stated for the sheaves with sections lifted to the universe of the objects of the small
étale site, where the tensor product of sheaves of modules is defined.

## Main definitions

* `AlgebraicGeometry.SmallEtale.sectionsAsImageSectionsModuleULift`: the global functions
  `V ↦ Γ(V, 𝒪_V)`, as a presheaf of modules over `(f : V ⟶ S) ↦ 𝒪_S(f(V))`.
* `AlgebraicGeometry.SmallEtale.sheafificationIsoInverseImageStructure`: its sheafification is the
  structure sheaf, as an `ε⁻¹𝒪_{S_Zar}`-module.

## Main results

* `AlgebraicGeometry.SmallEtale.isFlatMapULift_inverseImageStructureMap`: the structure map of `ε`
  is flat.

## References

* [Stacks Project, Tag 0GNA](https://stacks.math.columbia.edu/tag/0GNA)
* [Stacks Project, Tag 0GN1](https://stacks.math.columbia.edu/tag/0GN1)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace

namespace CategoryTheory.Presheaf

universe w z v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {P Q : Cᵒᵖ ⥤ CommRingCat.{w}} (φ : P ⟶ Q)

/-- Raising the universe of the sections of a morphism of presheaves of commutative rings does
not change its equalizer sieves. -/
theorem equalizerSieve_whiskerRight_commRingCatULift {X : Cᵒᵖ}
    (x y : ToType (((P ⋙ AlgebraicGeometry.SheafOfModules.commRingCatULift.{w, z}) ⋙
      forget₂ CommRingCat.{max w z} RingCat.{max w z}).obj X)) :
    equalizerSieve (F := (P ⋙ AlgebraicGeometry.SheafOfModules.commRingCatULift.{w, z}) ⋙
        forget₂ CommRingCat.{max w z} RingCat.{max w z}) x y
      = equalizerSieve (F := P) x.down y.down := by
  ext V i
  simp only [equalizerSieve_apply]
  exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ congrArg ULift.up h⟩

/-- Raising the universe of the sections of a morphism of presheaves of commutative rings does
not change its image sieves. -/
theorem imageSieve_whiskerRight_commRingCatULift {X : Cᵒᵖ}
    (s : ToType (((Q ⋙ AlgebraicGeometry.SheafOfModules.commRingCatULift.{w, z}) ⋙
      forget₂ CommRingCat.{max w z} RingCat.{max w z}).obj X)) :
    imageSieve (whiskerRight (whiskerRight φ
        AlgebraicGeometry.SheafOfModules.commRingCatULift.{w, z})
      (forget₂ CommRingCat.{max w z} RingCat.{max w z})) s = imageSieve φ s.down := by
  ext V i
  simp only [imageSieve_apply]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.down, congrArg ULift.down ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨ULift.up t, congrArg ULift.up ht⟩

/-- Raising the universe of the sections preserves local injectivity. -/
instance isLocallyInjective_whiskerRight_commRingCatULift [IsLocallyInjective J φ] :
    IsLocallyInjective J (whiskerRight (whiskerRight φ
        AlgebraicGeometry.SheafOfModules.commRingCatULift.{w, z})
      (forget₂ CommRingCat.{max w z} RingCat.{max w z})) where
  equalizerSieve_mem x y h := by
    rw [equalizerSieve_whiskerRight_commRingCatULift]
    exact equalizerSieve_mem J φ x.down y.down (congrArg ULift.down h)

/-- Raising the universe of the sections preserves local surjectivity. -/
instance isLocallySurjective_whiskerRight_commRingCatULift [IsLocallySurjective J φ] :
    IsLocallySurjective J (whiskerRight (whiskerRight φ
        AlgebraicGeometry.SheafOfModules.commRingCatULift.{w, z})
      (forget₂ CommRingCat.{max w z} RingCat.{max w z})) where
  imageSieve_mem s := by
    rw [imageSieve_whiskerRight_commRingCatULift]
    exact imageSieve_mem J φ s.down

end CategoryTheory.Presheaf

namespace AlgebraicGeometry.SheafOfModules

universe w z

/-- A flat ring map stays flat when the universe of its sections is raised. -/
theorem moduleFlat_compHom_commRingCatULift {A B : CommRingCat.{w}} (φ : A ⟶ B)
    (h : φ.hom.Flat) :
    @Module.Flat ↥(commRingCatULift.{w, z}.obj A) ↥(commRingCatULift.{w, z}.obj B) _ _
      (Module.compHom ↥(commRingCatULift.{w, z}.obj B)
        (commRingCatULift.{w, z}.map φ).hom) := by
  let : Algebra A B := φ.hom.toAlgebra
  have hAB : Module.Flat A B := h
  have h2 : @Module.Flat (ULift.{z} A) (ULift.{z} B) _ _ ULift.module := by
    rw [Module.Flat.ulift_left_iff, Module.Flat.ulift_right_iff]
    exact hAB
  have hinst : (ULift.module : Module (ULift.{z} A) (ULift.{z} B))
      = Module.compHom ↥(commRingCatULift.{w, z}.obj B)
        (commRingCatULift.{w, z}.map φ).hom :=
    Module.ext' _ _ fun _ _ ↦ rfl
  exact hinst ▸ h2

end AlgebraicGeometry.SheafOfModules

namespace AlgebraicGeometry.SmallEtale

universe u

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For an object `f : V ⟶ S` of the small étale site, the restriction `𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)` is
the map on sections of `f` over the open `f(V)`. -/
theorem imageSectionsRestriction_app_eq_appLE (V : SmallEtale B S hS)
    (e : (⊤ : ((toScheme B S hS).obj V).Opens) ≤ V.obj.hom.hom ⁻¹ᵁ imageOpen B S hS V) :
    (imageSectionsRestriction B S hS).app (op V)
      = V.obj.hom.hom.appLE (imageOpen B S hS V) ⊤ e := by
  have h0 : (imageSectionsRestriction B S hS).app (op V)
      = (Scheme.Opens.topIso (imageOpen B S hS V)).inv ≫
        (commRingStructureSheaf B S hS).obj.map (toImageOpen B S hS V).op := rfl
  have h1 : (Scheme.Opens.topIso (imageOpen B S hS V)).inv
      = (imageOpen B S hS V).ι.appLE (imageOpen B S hS V) ⊤
        (imageOpen B S hS V).ι_preimage_self.ge := by
    rw [Scheme.Opens.ι_appLE]
    exact congrArg S.presheaf.map (Subsingleton.elim _ _)
  have h2 : (commRingStructureSheaf B S hS).obj.map (toImageOpen B S hS V).op
      = ((toImageOpen B S hS V).hom.left.hom).appTop := rfl
  have h3 : ((toImageOpen B S hS V).hom.left.hom).appTop
      = ((toImageOpen B S hS V).hom.left.hom).appLE ⊤ ⊤ (fun _ _ ↦ trivial) :=
    (Scheme.Hom.appLE_eq_app _).symm
  revert e
  rw [BigEtaleOver.hom_hom_eq B S hS (toImageOpen B S hS V).hom]
  intro e
  rw [h0, h1, h2, h3]
  exact Scheme.Hom.appLE_comp_appLE ..

/-- The sheaf `ε⁻¹𝒪_{S_Zar}`, with its sections lifted to the universe of the objects of the
small étale site. -/
noncomputable abbrev inverseImageULift :
    Sheaf (topology B S hS) CommRingCat.{u + 1} :=
  (SheafOfModules.sheafULift.{u, u + 1, u} (topology B S hS)).obj
    ((inverseImageCommRing B S hS).obj S.zariskiCommRingSheaf)

/-- The structure sheaf of the small étale site, with its sections lifted to the universe of the
objects of the site. -/
noncomputable abbrev commRingStructureSheafULift :
    Sheaf (topology B S hS) CommRingCat.{u + 1} :=
  (SheafOfModules.sheafULift.{u, u + 1, u} (topology B S hS)).obj (commRingStructureSheaf B S hS)

/-- The presheaf `(f : V ⟶ S) ↦ 𝒪_S(f(V))`, with its sections lifted to the universe of the
objects of the small étale site. -/
noncomputable abbrev imageSectionsPresheafULift :
    (SmallEtale B S hS)ᵒᵖ ⥤ CommRingCat.{u + 1} :=
  imageSectionsPresheaf B S hS ⋙ SheafOfModules.commRingCatULift.{u, u + 1}

/-- The comparison map from the presheaf `(f : V ⟶ S) ↦ 𝒪_S(f(V))` to `ε⁻¹𝒪_{S_Zar}`, with lifted
sections. -/
noncomputable abbrev imageSectionsToInverseImageRingULift :
    imageSectionsPresheafULift B S hS ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1} ⟶
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u + 1, u, u + 1}
        (inverseImageULift B S hS)).obj :=
  whiskerRight (whiskerRight (imageSectionsToInverseImage B S hS)
    SheafOfModules.commRingCatULift.{u, u + 1}) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})

/-- The comparison map from the presheaf `(f : V ⟶ S) ↦ 𝒪_S(f(V))` to `ε⁻¹𝒪_{S_Zar}`, with lifted
sections, is locally injective. -/
instance isLocallyInjective_imageSectionsToInverseImageRingULift :
    Presheaf.IsLocallyInjective (topology B S hS)
      (imageSectionsToInverseImageRingULift B S hS) :=
  Presheaf.isLocallyInjective_whiskerRight_commRingCatULift.{u, u + 1} (topology B S hS)
    (imageSectionsToInverseImage B S hS)

/-- The comparison map from the presheaf `(f : V ⟶ S) ↦ 𝒪_S(f(V))` to `ε⁻¹𝒪_{S_Zar}`, with lifted
sections, is locally surjective. -/
instance isLocallySurjective_imageSectionsToInverseImageRingULift :
    Presheaf.IsLocallySurjective (topology B S hS)
      (imageSectionsToInverseImageRingULift B S hS) :=
  Presheaf.isLocallySurjective_whiskerRight_commRingCatULift.{u, u + 1} (topology B S hS)
    (imageSectionsToInverseImage B S hS)

/-- The restriction `𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)`, with lifted sections. -/
noncomputable abbrev imageSectionsRestrictionRingULift :
    imageSectionsPresheafULift B S hS ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1} ⟶
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u + 1, u, u + 1}
        (commRingStructureSheafULift B S hS)).obj :=
  whiskerRight (whiskerRight (imageSectionsRestriction B S hS)
    SheafOfModules.commRingCatULift.{u, u + 1}) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})

/-- The global functions `V ↦ Γ(V, 𝒪_V)` with lifted sections, as a presheaf of modules over
`(f : V ⟶ S) ↦ 𝒪_S(f(V))`. -/
noncomputable def sectionsAsImageSectionsModuleULift :
    PresheafOfModules.{u + 1}
      (imageSectionsPresheafULift B S hS ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) :=
  (PresheafOfModules.restrictScalars (imageSectionsRestrictionRingULift B S hS)).obj
    (PresheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf.{u + 1, u, u + 1}
      (commRingStructureSheafULift B S hS)).obj)

/-- The comparison map to `ε⁻¹𝒪_{S_Zar}` followed by the structure map of `ε` is the restriction
`𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)`, with lifted sections. -/
theorem imageSectionsToInverseImageRingULift_comp :
    imageSectionsToInverseImageRingULift B S hS ≫
        ((sheafCompose (topology B S hS)
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          ((SheafOfModules.sheafULift.{u, u + 1, u} (topology B S hS)).map
            (inverseImageStructureMap B S hS))).hom
      = imageSectionsRestrictionRingULift B S hS := by
  have h := congrArg (fun ψ ↦ whiskerRight
    (whiskerRight ψ SheafOfModules.commRingCatULift.{u, u + 1})
    (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}))
    (imageSectionsToInverseImage_comp_inverseImageStructureMap B S hS)
  simp only [whiskerRight_comp] at h
  exact h

/-- The restriction of the structure sheaf along the comparison map to `ε⁻¹𝒪_{S_Zar}` and the
structure map of `ε` is the presheaf of modules of global functions over
`(f : V ⟶ S) ↦ 𝒪_S(f(V))`. -/
theorem forget_restrictScalars_uliftRestrictedUnit :
    (_root_.SheafOfModules.forget _ ⋙
          PresheafOfModules.restrictScalars (imageSectionsToInverseImageRingULift B S hS)).obj
        (SheafOfModules.uliftRestrictedUnit.{u, u + 1, u} (inverseImageStructureMap B S hS))
      = sectionsAsImageSectionsModuleULift B S hS := by
  have h : (_root_.SheafOfModules.forget _ ⋙
        PresheafOfModules.restrictScalars (imageSectionsToInverseImageRingULift B S hS)).obj
        (SheafOfModules.uliftRestrictedUnit.{u, u + 1, u} (inverseImageStructureMap B S hS))
      = (PresheafOfModules.restrictScalars (imageSectionsToInverseImageRingULift B S hS ≫
          ((sheafCompose (topology B S hS) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
            ((SheafOfModules.sheafULift.{u, u + 1, u} (topology B S hS)).map
              (inverseImageStructureMap B S hS))).hom)).obj
        (PresheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf.{u + 1, u, u + 1}
          (commRingStructureSheafULift B S hS)).obj) := rfl
  exact h.trans (congrArg (fun ψ ↦ (PresheafOfModules.restrictScalars ψ).obj _)
    (imageSectionsToInverseImageRingULift_comp B S hS))

/-- The sheafification of the presheaf of modules `V ↦ Γ(V, 𝒪_V)` over `(f : V ⟶ S) ↦ 𝒪_S(f(V))`
is the structure sheaf, as an `ε⁻¹𝒪_{S_Zar}`-module. -/
noncomputable def sheafificationIsoInverseImageStructure :
    (PresheafOfModules.sheafification.{u + 1, u, u + 1, u + 1}
          (imageSectionsToInverseImageRingULift B S hS)).obj
        (sectionsAsImageSectionsModuleULift B S hS)
      ≅ SheafOfModules.uliftRestrictedUnit.{u, u + 1, u} (inverseImageStructureMap B S hS) :=
  have : IsIso ((PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
      (imageSectionsToInverseImageRingULift B S hS)).counit.app
      (SheafOfModules.uliftRestrictedUnit.{u, u + 1, u} (inverseImageStructureMap B S hS))) :=
    NatIso.isIso_app_of_isIso _ _
  ((PresheafOfModules.sheafification.{u + 1, u, u + 1, u + 1}
        (imageSectionsToInverseImageRingULift B S hS)).mapIso
      (eqToIso (forget_restrictScalars_uliftRestrictedUnit B S hS))).symm ≪≫
    asIso ((PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
      (imageSectionsToInverseImageRingULift B S hS)).counit.app _)

/-- On a member `f : V ⟶ S` of the covering by affine opens with affine open image, `Γ(V, 𝒪_V)`
is flat over `𝒪_S(f(V))`. -/
theorem moduleFlat_sectionsAsImageSectionsModuleULift (T : SmallEtale B S hS)
    (i : AffineImageIndex B S hS T) :
    Module.Flat ((imageSectionsPresheafULift B S hS).obj
        (op ((affineImageCover B S hS T).X i)))
      ((sectionsAsImageSectionsModuleULift B S hS).obj
        (op ((affineImageCover B S hS T).X i))) := by
  have himg : imageOpen B S hS ((affineImageCover B S hS T).X i) = (i.down.2.1 : S.Opens) :=
    TopologicalSpace.Opens.ext
      ((imageOpen_coe B S hS _).trans (range_affineImageCover_X B S hS T i))
  have e : (⊤ : ((toScheme B S hS).obj ((affineImageCover B S hS T).X i)).Opens) ≤
      ((affineImageCover B S hS T).X i).obj.hom.hom ⁻¹ᵁ
        imageOpen B S hS ((affineImageCover B S hS T).X i) :=
    fun x _ ↦ ⟨x, rfl⟩
  have hr : ((imageSectionsRestriction B S hS).app
      (op ((affineImageCover B S hS T).X i))).hom.Flat := by
    rw [imageSectionsRestriction_app_eq_appLE B S hS _ e]
    exact ((((affineImageCover B S hS T).X i).obj.hom.hom).appLE_congr e himg rfl
      (fun φ ↦ φ.hom.Flat)).mpr (flat_appLE_affineImageCover B S hS T i _)
  exact SheafOfModules.moduleFlat_compHom_commRingCatULift.{u, u + 1}
    ((imageSectionsRestriction B S hS).app (op ((affineImageCover B S hS T).X i))) hr

/-- Every object of the small étale site is covered by objects `f : V ⟶ S` such that `Γ(V, 𝒪_V)`
is flat over `𝒪_S(f(V))`. -/
theorem exists_cover_moduleFlat_sectionsAsImageSectionsModuleULift
    (T : SmallEtale B S hS) :
    ∃ (I : Type (u + 1)) (X : I → SmallEtale B S hS) (g : ∀ i, X i ⟶ T),
      Sieve.ofArrows X g ∈ topology B S hS T ∧
        ∀ i, Module.Flat ((imageSectionsPresheafULift B S hS).obj (op (X i)))
          ((sectionsAsImageSectionsModuleULift B S hS).obj (op (X i))) :=
  ⟨AffineImageIndex B S hS T, (affineImageCover B S hS T).X,
    (affineImageCover B S hS T).f, mem_topology_sieve₀_affineImageCover B S hS T,
    moduleFlat_sectionsAsImageSectionsModuleULift B S hS T⟩

/-- The morphism of ringed sites `ε` from the small étale site to the small Zariski site of `S`
is flat: the structure sheaf of the small étale site is flat over `ε⁻¹𝒪_{S_Zar}`. -/
@[stacks 0GNA, stacks 08H8 "flatness"]
theorem isFlatMapULift_inverseImageStructureMap :
    AlgebraicGeometry.SheafOfModules.IsFlatMapULift.{u, u + 1, u}
      (inverseImageStructureMap B S hS) := by
  refine SheafOfModules.isFlatMapULift_of_isFlatULift_of_iso
    (inverseImageStructureMap B S hS) ?_ (sheafificationIsoInverseImageStructure B S hS)
  exact DCAG.SheafOfModules.FlatSheafification.isFlat_sheafification_of_locally_objectwise_flat
    (topology B S hS) (imageSectionsToInverseImageRingULift B S hS)
    (sectionsAsImageSectionsModuleULift B S hS)
    (exists_cover_moduleFlat_sectionsAsImageSectionsModuleULift B S hS)

end AlgebraicGeometry.SmallEtale

end
