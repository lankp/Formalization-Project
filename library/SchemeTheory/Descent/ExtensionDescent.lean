/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import SchemeTheory.Varieties.Defs.SchemeTheoreticImage

/-!
# Descent of the extension of a morphism

Let $Y$ be a separated scheme over $S$, let $g \colon U \to Y$ be a morphism over $S$ defined on a
dense open subscheme $U$ of $X$, and let $p \colon X' \to X$ be a faithfully flat quasi-compact
morphism. If $g$ extends to $X$ after the base change along $p$, then it extends to $X$: the graph
of the extension is the scheme-theoretic image of $U$ in $X \times_S Y$, whose formation commutes
with the flat base change along $p$.

## Main results

* `AlgebraicGeometry.exists_section_of_flat_surjective`
* `AlgebraicGeometry.exists_extension_of_flat_surjective`

## References

* [Stacks, Tag 081I]

## Tags

faithfully flat descent, scheme-theoretic image
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- Let $a \colon A \to Z$ and $b \colon A \to X$ be scheme-theoretically dominant, let
$j \colon Z \to W$ and $s \colon X \to W$ be closed immersions with $j \circ a = s \circ b$, and let
$r \colon W \to X$ be a retraction of $s$. Then $Z$ and $X$ are both the scheme-theoretic image of
$A$ in $W$, and $r \circ j$ is the isomorphism between them. -/
theorem isIso_comp_and_comp_eq_of_isSchemeTheoreticallyDominant {A Z X W : Scheme.{u}} {a : A ⟶ Z}
    {b : A ⟶ X} {j : Z ⟶ W} {s : X ⟶ W} {r : W ⟶ X} [IsSchemeTheoreticallyDominant a]
    [IsSchemeTheoreticallyDominant b] [IsClosedImmersion j] [IsClosedImmersion s]
    (h : a ≫ j = b ≫ s) (hr : s ≫ r = 𝟙 X) : IsIso (j ≫ r) ∧ (j ≫ r) ≫ s = j := by
  have hk : j.ker = s.ker := by
    have := congrArg Scheme.Hom.ker h
    rwa [Scheme.Hom.ker_comp, Scheme.Hom.ker_comp, a.ker_eq_bot, b.ker_eq_bot,
      Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.map_bot] at this
  let c := IsClosedImmersion.lift s j hk.ge
  have hc : c ≫ s = j := IsClosedImmersion.lift_fac _ _ _
  have h1 : j ≫ r = c := by rw [← hc, Category.assoc, hr, Category.comp_id]
  exact h1 ▸ ⟨IsClosedImmersion.isIso_lift s j hk.symm, hc⟩

/-- Let $r \colon W \to X$ be a separated morphism and let $g \colon U \to W$ be a quasi-compact
morphism. Let $p \colon X' \to X$ be a faithfully flat quasi-compact morphism such that
$U \times_X X' \to X'$ is scheme-theoretically dominant. If the morphism
$U \times_X X' \to W \times_X X'$ given by $g$ extends to a section over $X'$, then $g$ extends to a
section of $r$. -/
theorem exists_section_of_flat_surjective {X W U X' : Scheme.{u}} {r : W ⟶ X}
    [AlgebraicGeometry.IsSeparated r] (g : U ⟶ W) [QuasiCompact g] (p : X' ⟶ X) [Flat p]
    [Surjective p] [QuasiCompact p] [IsSchemeTheoreticallyDominant (pullback.snd (g ≫ r) p)]
    (s' : X' ⟶ W) (hs' : s' ≫ r = p)
    (w : pullback.fst (g ≫ r) p ≫ g = pullback.snd (g ≫ r) p ≫ s') :
    ∃ s : X ⟶ W, s ≫ r = 𝟙 X ∧ (g ≫ r) ≫ s = g ∧ p ≫ s = s' := by
  let q := g.imageι ≫ r
  have : IsSchemeTheoreticallyDominant g.toImage := toImage_isSchemeTheoreticallyDominant g
  have hq : g.toImage ≫ q = g ≫ r := g.toImage_imageι_assoc r
  let s : X' ⟶ pullback r p := pullback.lift s' (𝟙 _) (by simp [hs'])
  have hs : s ≫ pullback.snd r p = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsClosedImmersion (s ≫ pullback.snd r p) := hs ▸ inferInstance
  have : IsClosedImmersion s := .of_comp s (pullback.snd r p)
  let j : pullback q p ⟶ pullback r p :=
    pullback.map q p r p g.imageι (𝟙 _) (𝟙 _) (by simp [q]) (by simp)
  let a : pullback (g ≫ r) p ⟶ pullback q p :=
    pullback.map (g ≫ r) p q p g.toImage (𝟙 _) (𝟙 _) (by simp [hq]) (by simp)
  have hj : IsPullback (pullback.fst q p) j g.imageι (pullback.fst r p) :=
    IsPullback.of_bot (by simpa [j, q] using IsPullback.of_hasPullback q p)
      (by simp [j]) (IsPullback.of_hasPullback r p)
  have ha : IsPullback (pullback.fst (g ≫ r) p) a g.toImage (pullback.fst q p) :=
    IsPullback.of_bot (by simpa [a, hq] using IsPullback.of_hasPullback (g ≫ r) p)
      (by simp [a]) (IsPullback.of_hasPullback q p)
  have : IsClosedImmersion j := MorphismProperty.of_isPullback hj inferInstance
  have : IsSchemeTheoreticallyDominant a := .of_isPullback ha
  obtain ⟨h1, h2⟩ := isIso_comp_and_comp_eq_of_isSchemeTheoreticallyDominant (a := a) (j := j)
    (b := pullback.snd (g ≫ r) p) (pullback.hom_ext (by simp [a, j, s, w]) (by simp [a, j, s])) hs
  have h3 : j ≫ pullback.snd r p = pullback.snd q p := by simp [j]
  rw [h3] at h1 h2
  have h4 : IsIso q := MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := .isomorphisms Scheme.{u}) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := q) (g := p)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h1
  refine ⟨inv q ≫ g.imageι, by simp [q], by rw [← hq]; simp, ?_⟩
  rw [← cancel_epi (pullback.snd q p), ← pullback.condition_assoc, IsIso.hom_inv_id_assoc, hj.w,
    ← h2, Category.assoc, pullback.lift_fst]

/-- Let $Y$ be separated over $S$, let $i \colon U \to X$ and $g \colon U \to Y$ be morphisms over
$S$ and let $p \colon X' \to X$ be a faithfully flat quasi-compact morphism such that the base
change $U' \to X'$ of $i$ is scheme-theoretically dominant, for instance a dense open immersion into
a reduced scheme. If the restriction of a morphism $h' \colon X' \to Y$ over $S$ to $U'$ is the
composition with $g$, then $h'$ is the composition of $p$ with a morphism $h \colon X \to Y$ over
$S$ which extends $g$. -/
theorem exists_extension_of_flat_surjective {S X Y U X' : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S}
    [AlgebraicGeometry.IsSeparated y] (i : U ⟶ X) [QuasiCompact i] (g : U ⟶ Y)
    (hg : g ≫ y = i ≫ x) (p : X' ⟶ X) [Flat p] [Surjective p] [QuasiCompact p]
    [IsSchemeTheoreticallyDominant (pullback.snd i p)] (h' : X' ⟶ Y) (hh' : h' ≫ y = p ≫ x)
    (w : pullback.fst i p ≫ g = pullback.snd i p ≫ h') :
    ∃ h : X ⟶ Y, h ≫ y = x ∧ i ≫ h = g ∧ p ≫ h = h' := by
  obtain ⟨g₀, rfl, rfl⟩ : ∃ g₀ : U ⟶ pullback x y,
      g₀ ≫ pullback.fst x y = i ∧ g₀ ≫ pullback.snd x y = g :=
    ⟨pullback.lift i g hg.symm, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have : QuasiCompact g₀ := QuasiCompact.of_comp g₀ (pullback.fst x y)
  obtain ⟨s, h1, h2, h3⟩ := exists_section_of_flat_surjective (r := pullback.fst x y) g₀ p
    (pullback.lift p h' hh'.symm) (pullback.lift_fst _ _ _)
    (pullback.hom_ext (by simpa using pullback.condition) (by simpa using w))
  exact ⟨s ≫ pullback.snd x y, by rw [Category.assoc, ← pullback.condition, reassoc_of% h1],
    by rw [← Category.assoc, h2], by rw [reassoc_of% h3, pullback.lift_snd]⟩

end AlgebraicGeometry
