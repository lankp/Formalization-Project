/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/UnitFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Sites.QuasiCompact.ModuleSections

/-!
# The unit of pullback and pushforward at a free module

Let `F` be a morphism of ringed sites. The unit `𝓕 ⟶ F_* F^* 𝓕` at a free module `𝓕` is an
isomorphism on the sections over an object `T` if `T` and its image are quasi-compact and the
structure sheaves agree at `T`: sections over a quasi-compact object commute with direct sums.

## Main results

* `SheafOfModules.ιFree_comp_unit_app_free_comp`: the unit at a free module on each summand.
* `SheafOfModules.isIso_toSheaf_map_unit_app_free_app`: the unit at a free module is an isomorphism
  on the sections over a quasi-compact object.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0935](https://stacks.math.columbia.edu/tag/0935)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ v₂ u₁ u₂ u

/-- A morphism between coproducts of copies of `X` and of `Y` that is compatible with the
inclusions and with an isomorphism `X ≅ Y` is an isomorphism. -/
private theorem CategoryTheory.Limits.isIso_of_isColimit_cofan {A : Type u₁} [Category.{v₁} A]
    {I : Type u} {X Y : A} {c : Cofan (fun _ : I ↦ X)} {d : Cofan (fun _ : I ↦ Y)}
    (hc : IsColimit c) (hd : IsColimit d) (g : X ⟶ Y) [IsIso g] (f : c.pt ⟶ d.pt)
    (hf : ∀ i, c.inj i ≫ f = g ≫ d.inj i) : IsIso f := by
  refine ⟨Cofan.IsColimit.desc hd (fun i ↦ inv g ≫ c.inj i), ?_, ?_⟩
  · exact Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by
      rw [Category.comp_id, ← Category.assoc, hf i, Category.assoc,
        Cofan.IsColimit.fac hd, IsIso.hom_inv_id_assoc]
  · exact Cofan.IsColimit.hom_ext hd _ _ fun i ↦ by
      rw [Category.comp_id, ← Category.assoc, Cofan.IsColimit.fac hd, Category.assoc, hf i,
        IsIso.inv_hom_id_assoc]

namespace SheafOfModules

section SectionsAt

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

/-- The functor that sends a sheaf of modules to the abelian group of its sections over `T`. -/
private noncomputable abbrev sectionsAt (R : Sheaf J RingCat.{u}) (T : C) :
    SheafOfModules.{u} R ⥤ AddCommGrpCat.{u} :=
  toSheaf.{u} R ⋙ (sheafSections J AddCommGrpCat.{u}).obj (op T)

/-- A functor on sheaves of modules that preserves coproducts sends a free module to the
coproduct of the images of its summands. -/
private noncomputable def isColimitCofanMapFree {R : Sheaf J RingCat.{u}}
    (E : SheafOfModules.{u} R ⥤ AddCommGrpCat.{u}) (I : Type u)
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [PreservesColimitsOfShape (Discrete I) E] :
    IsColimit (Cofan.mk (E.obj (free (R := R) I)) fun i ↦ E.map (ιFree i)) :=
  (Cofan.isColimitMapCoconeEquiv E _ (freeCofan I)) (isColimitOfPreserves E (isColimitFreeCofan I))

end SectionsAt

section Unit

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
  [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [F.Final]

/-- The morphism `free I ⟶ F_* F^* (free I) ≅ F_* (free I)` is, on the summand of index `i`, the
comparison of the structure sheaves followed by the direct image of the inclusion of the summand
of index `i`. -/
theorem ιFree_comp_unit_app_free_comp (I : Type u) (i : I) :
    ιFree i ≫ (pullbackPushforwardAdjunction.{u} φ).unit.app (free (R := S) I) ≫
        (pushforward.{u} φ).map (pullbackObjFreeIso φ I).hom
      = unitToPushforwardObjUnit φ ≫ (pushforward.{u} φ).map (ιFree i) := by
  have hnat := (pullbackPushforwardAdjunction.{u} φ).unit.naturality
    (ιFree (R := S) (I := I) i)
  simp only [Functor.id_map, Functor.comp_map] at hnat
  rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp,
    pullback_map_ιFree_comp_pullbackObjFreeIso_hom φ i, Functor.map_comp, ← Category.assoc]
  congr 1
  rw [← pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ,
    Adjunction.homEquiv_unit]

/-- The morphism `free I ⟶ F_* F^* (free I) ≅ F_* (free I)` is an isomorphism on the sections
over `T` if `T` and `F.obj T` are quasi-compact and the comparison of the structure sheaves is an
isomorphism at `T`. -/
private theorem isIso_sectionsAt_map_unit_app_free_comp (T : C)
    (hTqc : J.IsQuasiCompactObject T) (hFT : K.IsQuasiCompactObject (F.obj T))
    (hφ : IsIso (φ.hom.app (op T))) (I : Type u) :
    IsIso ((sectionsAt S T).map
      ((pullbackPushforwardAdjunction.{u} φ).unit.app (free (R := S) I) ≫
        (pushforward.{u} φ).map (pullbackObjFreeIso φ I).hom)) := by
  have hE : PreservesColimitsOfShape (Discrete I) (sectionsAt S T) :=
    DCAG.Sites.sheafOfModules_sections_preserves_coproducts J S T hTqc I
  have hG : PreservesColimitsOfShape (Discrete I) (pushforward.{u} φ ⋙ sectionsAt S T) :=
    DCAG.Sites.sheafOfModules_sections_preserves_coproducts K R (F.obj T) hFT I
  have hiso : IsIso ((sectionsAt S T).map (unitToPushforwardObjUnit φ)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso (φ.hom.app (op T))
  have key : ∀ i : I, (sectionsAt S T).map (ιFree (R := S) (I := I) i) ≫
      (sectionsAt S T).map
        ((pullbackPushforwardAdjunction.{u} φ).unit.app (free (R := S) I) ≫
          (pushforward.{u} φ).map (pullbackObjFreeIso φ I).hom)
      = (sectionsAt S T).map (unitToPushforwardObjUnit φ) ≫
        (pushforward.{u} φ ⋙ sectionsAt S T).map (ιFree (R := R) (I := I) i) := by
    intro i
    rw [← Functor.map_comp, ιFree_comp_unit_app_free_comp φ I i]
    exact (sectionsAt S T).map_comp _ _
  exact isIso_of_isColimit_cofan (isColimitCofanMapFree (sectionsAt S T) I)
    (isColimitCofanMapFree (pushforward.{u} φ ⋙ sectionsAt S T) I)
    ((sectionsAt S T).map (unitToPushforwardObjUnit φ)) _ key

/-- The unit `free I ⟶ F_* F^* (free I)` is an isomorphism on the sections over `T` if `T` and
`F.obj T` are quasi-compact and the comparison of the structure sheaves is an isomorphism at `T`. -/
theorem isIso_toSheaf_map_unit_app_free_app (T : C)
    (hTqc : J.IsQuasiCompactObject T) (hFT : K.IsQuasiCompactObject (F.obj T))
    (hφ : IsIso (φ.hom.app (op T))) (I : Type u) :
    IsIso ((((toSheaf.{u} S).map
      ((pullbackPushforwardAdjunction.{u} φ).unit.app (free (R := S) I))).hom.app (op T))) := by
  have hb : IsIso ((sectionsAt S T).map
      ((pushforward.{u} φ).map (pullbackObjFreeIso φ I).hom)) :=
    Functor.map_isIso _ _
  have hcomp : IsIso ((((toSheaf.{u} S).map
      ((pullbackPushforwardAdjunction.{u} φ).unit.app (free (R := S) I))).hom.app (op T)) ≫
      (sectionsAt S T).map ((pushforward.{u} φ).map (pullbackObjFreeIso φ I).hom)) := by
    have h := isIso_sectionsAt_map_unit_app_free_comp φ T hTqc hFT hφ I
    rw [Functor.map_comp] at h
    exact h
  exact IsIso.of_isIso_comp_right _ ((sectionsAt S T).map
    ((pushforward.{u} φ).map (pullbackObjFreeIso φ I).hom))

end Unit

end SheafOfModules

end
