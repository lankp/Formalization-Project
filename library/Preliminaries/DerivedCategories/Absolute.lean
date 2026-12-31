/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Absolute.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Preliminaries.DerivedCategories.OrthogonalResolutions
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived functors given by resolutions are absolute

Let `L : C ⥤ D` be a localization functor for a class `W` of morphisms. A resolution of `X` is a
morphism `P ⟶ X` in `W` such that `L` is bijective on the morphisms from `P`. If all objects have
resolutions, then every functor `F` on `C` has a left derived functor `LF`. This file shows that it
is absolute: for every functor `G` the composite `LF ⋙ G` is the left derived functor of `F ⋙ G`.
The same holds for right derived functors and resolutions `X ⟶ I`.

This is the hypothesis of `CategoryTheory.Adjunction.derived`, which gives the adjunction of the
derived functors of two adjoint functors.

## Main results

* `CategoryTheory.Functor.hasPointwiseLeftDerivedFunctor_of_resolutions`,
  `CategoryTheory.Functor.hasPointwiseRightDerivedFunctor_of_coresolutions`: the derived functors
  exist.
* `CategoryTheory.Functor.isIso_of_isIso_app_of_resolutions`,
  `CategoryTheory.Functor.isIso_of_isIso_app_of_coresolutions`: a natural transformation of functors
  on `D` is an isomorphism if it is one at the resolutions.
* `CategoryTheory.Functor.isLeftDerivedFunctor_comp_of_resolutions`,
  `CategoryTheory.Functor.isRightDerivedFunctor_comp_of_coresolutions`: the derived functors are
  absolute.

## References

* [Stacks Project, Tag 06XN](https://stacks.math.columbia.edu/tag/06XN)
* [Stacks Project, Tag 0FND](https://stacks.math.columbia.edu/tag/0FND)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H] {H' : Type u₄} [Category.{v₄} H']

/-! ### The comparison map of a derived functor at a resolving object -/

/-- Let `E` be a right extension of `F` along `L` that is a pointwise right Kan extension at `L(P)`.
If `L` is bijective on the morphisms from `P`, then the morphism of `E` is an isomorphism at `P`. -/
@[sga "4 I 5.7" "more general"]
theorem RightExtension.isIso_hom_app_of_bijective {L : C ⥤ D} {F : C ⥤ H}
    (E : L.RightExtension F) {P : C}
    (h : E.IsPointwiseRightKanExtensionAt (L.obj P))
    (hb : ∀ Y : C, Function.Bijective (L.map : (P ⟶ Y) → (L.obj P ⟶ L.obj Y))) :
    IsIso (E.hom.app P) := by
  have h' := h.isIso_π_app_of_isInitial _ (structuredArrowMkIdIsInitial L P hb)
  simpa using h'

/-- Let `E` be a left extension of `F` along `L` that is a pointwise left Kan extension at `L(I)`.
If `L` is bijective on the morphisms to `I`, then the morphism of `E` is an isomorphism at `I`. -/
theorem LeftExtension.isIso_hom_app_of_bijective {L : C ⥤ D} {F : C ⥤ H}
    (E : L.LeftExtension F) {I : C}
    (h : E.IsPointwiseLeftKanExtensionAt (L.obj I))
    (hb : ∀ Y : C, Function.Bijective (L.map : (Y ⟶ I) → (L.obj Y ⟶ L.obj I))) :
    IsIso (E.hom.app I) := by
  have h' := h.isIso_ι_app_of_isTerminal _ (costructuredArrowMkIdIsTerminal L I hb)
  simpa using h'

/-! ### Recognising an isomorphism on the resolving objects -/

section

variable {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W]

/-- Let every object `X` of `C` have a morphism `P ⟶ X` in `W` such that `L` is bijective on the
morphisms from `P`. If a natural transformation of functors on `D` is an isomorphism at the objects
`L(P)` for these `P`, then it is an isomorphism. -/
theorem isIso_of_isIso_app_of_resolutions {E₁ E₂ : D ⥤ H'} (γ : E₁ ⟶ E₂)
    (hres : ∀ X : C, ∃ (P : C) (s : P ⟶ X), W s ∧
      ∀ Y : C, Function.Bijective (L.map : (P ⟶ Y) → (L.obj P ⟶ L.obj Y)))
    (h : ∀ P : C, (∀ Y : C, Function.Bijective (L.map : (P ⟶ Y) → (L.obj P ⟶ L.obj Y))) →
      IsIso (γ.app (L.obj P))) :
    IsIso γ := by
  have := Localization.essSurj L W
  have happ : ∀ Y : D, IsIso (γ.app Y) := by
    intro Y
    obtain ⟨P, s, hs, hb⟩ := hres (L.objPreimage Y)
    have : IsIso (L.map s) := Localization.inverts L W s hs
    have := h P hb
    let e : L.obj P ≅ Y := asIso (L.map s) ≪≫ L.objObjPreimageIso Y
    have : IsIso (E₁.map e.hom ≫ γ.app Y) := by
      rw [γ.naturality e.hom]; infer_instance
    exact IsIso.of_isIso_comp_left (E₁.map e.hom) (γ.app Y)
  exact NatIso.isIso_of_isIso_app γ

/-- Let every object `X` of `C` have a morphism `X ⟶ I` in `W` such that `L` is bijective on the
morphisms to `I`. If a natural transformation of functors on `D` is an isomorphism at the objects
`L(I)` for these `I`, then it is an isomorphism. -/
theorem isIso_of_isIso_app_of_coresolutions {E₁ E₂ : D ⥤ H'} (γ : E₁ ⟶ E₂)
    (hres : ∀ X : C, ∃ (I : C) (s : X ⟶ I), W s ∧
      ∀ Y : C, Function.Bijective (L.map : (Y ⟶ I) → (L.obj Y ⟶ L.obj I)))
    (h : ∀ I : C, (∀ Y : C, Function.Bijective (L.map : (Y ⟶ I) → (L.obj Y ⟶ L.obj I))) →
      IsIso (γ.app (L.obj I))) :
    IsIso γ := by
  have := Localization.essSurj L W
  have happ : ∀ Y : D, IsIso (γ.app Y) := by
    intro Y
    obtain ⟨I, s, hs, hb⟩ := hres (L.objPreimage Y)
    have : IsIso (L.map s) := Localization.inverts L W s hs
    have := h I hb
    let e : Y ≅ L.obj I := (L.objObjPreimageIso Y).symm ≪≫ asIso (L.map s)
    have : IsIso (γ.app Y ≫ E₂.map e.hom) := by
      rw [← γ.naturality e.hom]; infer_instance
    exact IsIso.of_isIso_comp_right (γ.app Y) (E₂.map e.hom)
  exact NatIso.isIso_of_isIso_app γ

end

/-! ### Derived functors from resolutions, and their absoluteness -/

section Left

variable {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W]

/-- If every object `X` of `C` has a morphism `P ⟶ X` in `W` such that `L` is bijective on the
morphisms from `P`, then every functor on `C` has a pointwise left derived functor. -/
theorem hasPointwiseLeftDerivedFunctor_of_resolutions (F : C ⥤ H)
    (hres : ∀ X : C, ∃ (P : C) (s : P ⟶ X), W s ∧
      ∀ Y : C, Function.Bijective (L.map : (P ⟶ Y) → (L.obj P ⟶ L.obj Y))) :
    F.HasPointwiseLeftDerivedFunctor W := by
  intro X
  obtain ⟨P, s, hs, hb⟩ := hres X
  rw [← F.hasPointwiseLeftDerivedFunctorAt_iff_of_mem W s hs,
    F.hasPointwiseLeftDerivedFunctorAt_iff L W P]
  exact hasPointwiseRightKanExtensionAt_of_bijective L F P hb

/-- If `L` is bijective on the morphisms from `P`, then the counit of a left derived functor is an
isomorphism at `P`. -/
private theorem isIso_app_of_isLeftDerivedFunctor {F : C ⥤ H} {LF : D ⥤ H} (α : L ⋙ LF ⟶ F)
    [LF.IsLeftDerivedFunctor α W] [F.HasPointwiseLeftDerivedFunctor W] {P : C}
    (hb : ∀ Y : C, Function.Bijective (L.map : (P ⟶ Y) → (L.obj P ⟶ L.obj Y))) :
    IsIso (α.app P) :=
  (RightExtension.mk LF α).isIso_hom_app_of_bijective
    (isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor LF α W (L.obj P)) hb

/-- Let every object `X` of `C` have a morphism `P ⟶ X` in `W` such that `L` is bijective on the
morphisms from `P`. If `LF` is a left derived functor of `F`, then `LF ⋙ G` is one of `F ⋙ G` for
every functor `G`. -/
theorem isLeftDerivedFunctor_comp_of_resolutions {F : C ⥤ H} {LF : D ⥤ H}
    (α : L ⋙ LF ⟶ F) [LF.IsLeftDerivedFunctor α W] (G : H ⥤ H')
    (hres : ∀ X : C, ∃ (P : C) (s : P ⟶ X), W s ∧
      ∀ Y : C, Function.Bijective (L.map : (P ⟶ Y) → (L.obj P ⟶ L.obj Y))) :
    (LF ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator L LF G).inv ≫ Functor.whiskerRight α G) W := by
  have := hasPointwiseLeftDerivedFunctor_of_resolutions W F hres
  have := hasPointwiseLeftDerivedFunctor_of_resolutions W (F ⋙ G) hres
  have := (F ⋙ G).hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor W
  rw [((F ⋙ G).totalLeftDerived L W).isLeftDerivedFunctor_iff_isIso_leftDerivedLift
    ((F ⋙ G).totalLeftDerivedCounit L W) W (LF ⋙ G)
    ((Functor.associator L LF G).inv ≫ Functor.whiskerRight α G)]
  refine isIso_of_isIso_app_of_resolutions W _ hres fun P hb ↦ ?_
  have := isIso_app_of_isLeftDerivedFunctor W α hb
  have := isIso_app_of_isLeftDerivedFunctor W ((F ⋙ G).totalLeftDerivedCounit L W) hb
  have : IsIso ((((F ⋙ G).totalLeftDerived L W).leftDerivedLift
      ((F ⋙ G).totalLeftDerivedCounit L W) W (LF ⋙ G)
      ((Functor.associator L LF G).inv ≫ Functor.whiskerRight α G)).app (L.obj P) ≫
      ((F ⋙ G).totalLeftDerivedCounit L W).app P) := by
    rw [((F ⋙ G).totalLeftDerived L W).leftDerived_fac_app
      ((F ⋙ G).totalLeftDerivedCounit L W) W (LF ⋙ G)
      ((Functor.associator L LF G).inv ≫ Functor.whiskerRight α G) P]
    have h : ((Functor.associator L LF G).inv ≫ Functor.whiskerRight α G).app P
        = G.map (α.app P) := by simp
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (((F ⋙ G).totalLeftDerivedCounit L W).app P)

end Left

section Right

variable {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W]

/-- If every object `X` of `C` has a morphism `X ⟶ I` in `W` such that `L` is bijective on the
morphisms to `I`, then every functor on `C` has a pointwise right derived functor. -/
theorem hasPointwiseRightDerivedFunctor_of_coresolutions (F : C ⥤ H)
    (hres : ∀ X : C, ∃ (I : C) (s : X ⟶ I), W s ∧
      ∀ Y : C, Function.Bijective (L.map : (Y ⟶ I) → (L.obj Y ⟶ L.obj I))) :
    F.HasPointwiseRightDerivedFunctor W := by
  intro X
  obtain ⟨I, s, hs, hb⟩ := hres X
  rw [F.hasPointwiseRightDerivedFunctorAt_iff_of_mem W s hs,
    F.hasPointwiseRightDerivedFunctorAt_iff L W I]
  exact hasPointwiseLeftKanExtensionAt_of_bijective L F I hb

/-- If `L` is bijective on the morphisms to `I`, then the unit of a right derived functor is an
isomorphism at `I`. -/
private theorem isIso_app_of_isRightDerivedFunctor {F : C ⥤ H} {RF : D ⥤ H} (β : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor β W] [F.HasPointwiseRightDerivedFunctor W] {I : C}
    (hb : ∀ Y : C, Function.Bijective (L.map : (Y ⟶ I) → (L.obj Y ⟶ L.obj I))) :
    IsIso (β.app I) :=
  (LeftExtension.mk RF β).isIso_hom_app_of_bijective
    (isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor RF β W (L.obj I)) hb

/-- Let every object `X` of `C` have a morphism `X ⟶ I` in `W` such that `L` is bijective on the
morphisms to `I`. If `RF` is a right derived functor of `F`, then `RF ⋙ G` is one of `F ⋙ G` for
every functor `G`. -/
theorem isRightDerivedFunctor_comp_of_coresolutions {F : C ⥤ H} {RF : D ⥤ H}
    (β : F ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor β W] (G : H ⥤ H')
    (hres : ∀ X : C, ∃ (I : C) (s : X ⟶ I), W s ∧
      ∀ Y : C, Function.Bijective (L.map : (Y ⟶ I) → (L.obj Y ⟶ L.obj I))) :
    (RF ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight β G ≫ (Functor.associator L RF G).hom) W := by
  have := hasPointwiseRightDerivedFunctor_of_coresolutions W F hres
  have := hasPointwiseRightDerivedFunctor_of_coresolutions W (F ⋙ G) hres
  have := (F ⋙ G).hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W
  rw [((F ⋙ G).totalRightDerived L W).isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    ((F ⋙ G).totalRightDerivedUnit L W) W (RF ⋙ G)
    (Functor.whiskerRight β G ≫ (Functor.associator L RF G).hom)]
  refine isIso_of_isIso_app_of_coresolutions W _ hres fun I hb ↦ ?_
  have := isIso_app_of_isRightDerivedFunctor W β hb
  have := isIso_app_of_isRightDerivedFunctor W ((F ⋙ G).totalRightDerivedUnit L W) hb
  have : IsIso (((F ⋙ G).totalRightDerivedUnit L W).app I ≫
      (((F ⋙ G).totalRightDerived L W).rightDerivedDesc
        ((F ⋙ G).totalRightDerivedUnit L W) W (RF ⋙ G)
        (Functor.whiskerRight β G ≫ (Functor.associator L RF G).hom)).app (L.obj I)) := by
    rw [((F ⋙ G).totalRightDerived L W).rightDerived_fac_app
      ((F ⋙ G).totalRightDerivedUnit L W) W (RF ⋙ G)
      (Functor.whiskerRight β G ≫ (Functor.associator L RF G).hom) I]
    have h : (Functor.whiskerRight β G ≫ (Functor.associator L RF G).hom).app I
        = G.map (β.app I) := by simp
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (((F ⋙ G).totalRightDerivedUnit L W).app I) _

end Right

end Functor

end CategoryTheory

end
