/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/RelativeSmoothBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import SchemeTheory.MorphismsOfSchemes.Normalization.Functorial

/-!
# Relative normalization and smooth base change

Let `g : X ⟶ Y` be quasi-compact and quasi-separated and `w : W ⟶ Y` smooth. In every cartesian
square with these morphisms, the normalization of `W` in `X ×_Y W` is the base change of the
normalization of `Y` in `X`.

## Main results

* `AlgebraicGeometry.isPullback_normalizationMap_of_smooth`: the statement for relative
  normalizations.
* `AlgebraicGeometry.Scheme.Hom.normalizationMap_id`: the morphism of normalizations of the identity
  square is the identity.
* `AlgebraicGeometry.Scheme.Hom.isIso_normalizationMap`: the morphism of normalizations of a square
  with two isomorphisms is an isomorphism.

## References

* [Stacks Project, Tag 03GV](https://stacks.math.columbia.edu/tag/03GV)
* [Stacks Project, Tag 035J](https://stacks.math.columbia.edu/tag/035J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {Y₁ Y₂ X₁ X₂ : Scheme.{u}}

/-- The morphism of relative normalizations of the identity square is the identity. -/
theorem normalizationMap_id (f : Y₁ ⟶ X₁) [QuasiCompact f] [QuasiSeparated f] :
    normalizationMap f f (𝟙 Y₁) (𝟙 X₁) (by simp) = 𝟙 f.normalization :=
  (normalizationMap_unique f f (𝟙 Y₁) (𝟙 X₁) (by simp) (𝟙 _) (by simp) (by simp)).symm

/-- The morphisms of relative normalizations of mutually inverse squares are inverse to each other.
-/
private theorem normalizationMap_comp_normalizationMap_eq_id (f₁ : Y₁ ⟶ X₁) (f₂ : Y₂ ⟶ X₂)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    {gY : Y₂ ⟶ Y₁} {gX : X₂ ⟶ X₁} {gY' : Y₁ ⟶ Y₂} {gX' : X₁ ⟶ X₂}
    (sq : gY ≫ f₁ = f₂ ≫ gX) (sq' : gY' ≫ f₂ = f₁ ≫ gX')
    (hY : gY ≫ gY' = 𝟙 Y₂) (hX : gX ≫ gX' = 𝟙 X₂) :
    normalizationMap f₁ f₂ gY gX sq ≫ normalizationMap f₂ f₁ gY' gX' sq' = 𝟙 f₂.normalization := by
  rw [normalizationMap_unique f₂ f₂ (𝟙 Y₂) (𝟙 X₂) (by simp)
    (normalizationMap f₁ f₂ gY gX sq ≫ normalizationMap f₂ f₁ gY' gX' sq')
    (by rw [← Category.assoc, toNormalization_normalizationMap, Category.assoc,
      toNormalization_normalizationMap, ← Category.assoc, hY, Category.id_comp])
    (by rw [Category.assoc, normalizationMap_fromNormalization, ← Category.assoc,
      normalizationMap_fromNormalization, Category.assoc, hX, Category.comp_id]),
    normalizationMap_id]

/-- The morphism of relative normalizations of a square whose horizontal morphisms are isomorphisms
is an isomorphism. -/
theorem isIso_normalizationMap (f₁ : Y₁ ⟶ X₁) (f₂ : Y₂ ⟶ X₂)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (gY : Y₂ ⟶ Y₁) (gX : X₂ ⟶ X₁) [IsIso gY] [IsIso gX] (sq : gY ≫ f₁ = f₂ ≫ gX) :
    IsIso (normalizationMap f₁ f₂ gY gX sq) := by
  have sq' : inv gY ≫ f₂ = f₁ ≫ inv gX := by
    rw [← cancel_epi gY, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
      ← Category.assoc, sq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact ⟨normalizationMap f₂ f₁ (inv gY) (inv gX) sq',
    normalizationMap_comp_normalizationMap_eq_id f₁ f₂ sq sq' (IsIso.hom_inv_id _)
      (IsIso.hom_inv_id _),
    normalizationMap_comp_normalizationMap_eq_id f₂ f₁ sq' sq (IsIso.inv_hom_id _)
      (IsIso.inv_hom_id _)⟩

end Scheme.Hom

open Scheme.Hom

variable {X Y W XW : Scheme.{u}}

/-- Mathlib's morphism `AlgebraicGeometry.Scheme.Hom.normalizationPullback` followed by the
projection to the normalization of `Y` is `normalizationMap`. -/
theorem normalizationPullback_comp_fst (g : X ⟶ Y) [QuasiCompact g] [QuasiSeparated g]
    (w : W ⟶ Y) :
    g.normalizationPullback w ≫ pullback.fst g.fromNormalization w =
      normalizationMap g (pullback.snd g w) (pullback.fst g w) w pullback.condition :=
  normalizationMap_unique g (pullback.snd g w) (pullback.fst g w) w pullback.condition _
    (toNormalization_normalizationPullback_fst g w)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc,
      normalizationPullback_snd])

/-- For the chosen pullback of `g` along a smooth morphism `w`, the normalization of `W` is the base
change of the normalization of `Y`. -/
private theorem isPullback_normalizationPullback (g : X ⟶ Y) [QuasiCompact g] [QuasiSeparated g]
    (w : W ⟶ Y) [Smooth w] :
    IsPullback (g.normalizationPullback w ≫ pullback.fst g.fromNormalization w)
      (pullback.snd g w).fromNormalization g.fromNormalization w := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (g.normalizationPullback w)) rfl
    (normalizationPullback_snd g w)
  rw [Category.assoc, pullback.condition, ← Category.assoc, normalizationPullback_snd]

/-- **Stacks 03GV.** Let `g : X ⟶ Y` be quasi-compact and quasi-separated and `w : W ⟶ Y` smooth. In
a cartesian square with these morphisms, the normalization of `W` is the base change of the
normalization of `Y`. -/
@[stacks 03GV]
theorem isPullback_normalizationMap_of_smooth (g : X ⟶ Y) [QuasiCompact g] [QuasiSeparated g]
    (w : W ⟶ Y) [Smooth w] {a : XW ⟶ X} {p : XW ⟶ W}
    [QuasiCompact p] [QuasiSeparated p] (sq : IsPullback a p g w) :
    IsPullback (normalizationMap g p a w sq.w) p.fromNormalization g.fromNormalization w := by
  have hsnd : sq.isoPullback.inv ≫ p = pullback.snd g w ≫ 𝟙 W := by
    rw [Category.comp_id, Iso.inv_comp_eq, sq.isoPullback_hom_snd]
  have hfst : sq.isoPullback.inv ≫ a = pullback.fst g w := by
    rw [Iso.inv_comp_eq, sq.isoPullback_hom_fst]
  set m := normalizationMap p (pullback.snd g w) sq.isoPullback.inv (𝟙 W) hsnd with hm
  have hmiso : IsIso m := isIso_normalizationMap p (pullback.snd g w) _ _ hsnd
  have hchosen := isPullback_normalizationPullback g w
  have hleg₁ : g.normalizationPullback w ≫ pullback.fst g.fromNormalization w =
      m ≫ normalizationMap g p a w sq.w := by
    rw [normalizationPullback_comp_fst]
    refine (normalizationMap_unique g (pullback.snd g w) (pullback.fst g w) w
      pullback.condition _ ?_ ?_).symm
    · rw [← Category.assoc, hm, toNormalization_normalizationMap, Category.assoc,
        toNormalization_normalizationMap, ← Category.assoc, hfst]
    · rw [Category.assoc, normalizationMap_fromNormalization, ← Category.assoc, hm,
        normalizationMap_fromNormalization, Category.comp_id]
  have hleg₂ : (pullback.snd g w).fromNormalization = m ≫ p.fromNormalization := by
    rw [hm, normalizationMap_fromNormalization, Category.comp_id]
  rw [hleg₁, hleg₂] at hchosen
  refine IsPullback.of_iso_pullback ⟨normalizationMap_fromNormalization g p a w sq.w⟩
    ((asIso m).symm ≪≫ hchosen.isoPullback) ?_ ?_
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hchosen.isoPullback_hom_fst,
      ← Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.id_comp]
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hchosen.isoPullback_hom_snd,
      ← Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.id_comp]

end AlgebraicGeometry

end
