/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TorIndependenceFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceComp
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentThree.TorIndependenceBaseChange

/-!
# Tor independence and flat morphisms

## Main results

* `torIndependent_of_isPullback_of_isFlat`: let `U ⟶ V ⟶ W` be morphisms of algebraic spaces with
  `V` and `U` flat over `W`. Then `U` and the base change of `V` along any morphism to `W` are Tor
  independent over `V`.
* `torIndependent_baseChange_product_of_isFlat`: let `Y' ⟶ B'` and `Z' ⟶ X'` be flat, `Z'` an
  algebraic space over `X' ×_{B'} Y'`, and `X`, `Y` the base changes of `X'`, `Y'` along a morphism
  `B ⟶ B'`. Then `X ×_B Y` and `Z'` are Tor independent over `X' ×_{B'} Y'`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0CTA and 0CTQ
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `U ⟶ V ⟶ W` be morphisms of schemes with `V` and `U` flat over `W`.  Then `U` and the base
change of `V` along a morphism to `W` are Tor independent over `V`. -/
private theorem torIndependent_of_isPullback_of_flat {U V W W' V' : Scheme.{u}} {p : U ⟶ V}
    {q : V ⟶ W} {s : W' ⟶ W} {a : V' ⟶ V} {b : V' ⟶ W'} (sq : IsPullback a b q s) [Flat q]
    [Flat (p ≫ q)] : TorIndependent a p := by
  have h := torIndependent_pullback_product_of_flat s (𝟙 W) q (p ≫ q) p (Category.comp_id _)
  have h' := TorIndependent.comp_of_isPullback
    (q := pullback.snd (𝟙 W) q) (s := p) (π₁ := pullback.lift (p ≫ q) p (Category.comp_id _))
    (π₂ := 𝟙 U) (.of_vert_isIso ⟨by simp⟩) (torIndependent_of_flat_left _ _) h
  rw [pullback.lift_snd] at h'
  let i := sq.isoPullback ≪≫ (asIso (pullback.snd (pullback.snd (𝟙 W) s) (pullback.snd q s))).symm
  have hi : i.hom ≫ pullback.snd (pullback.snd (𝟙 W) s) (pullback.snd q s) ≫ pullback.fst q s =
      a := by simp [i]
  rw [← hi]
  exact h'.comp_of_isPullback (π₂ := pullback.snd _ _) (.of_hasPullback _ _)
    (torIndependent_of_flat_left _ _)

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A flat morphism of algebraic spaces is flat on étale charts of source and target. -/
private theorem flat_toScheme_map_of_isFlat {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : IsFlat B S hS f) {U V : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X}
    {c : yoneda.obj V ⟶ Y} {g : U ⟶ V} (ha : IsEtale B S hS a) (hc : IsEtale B S hS c)
    (h : yoneda.map g ≫ c = a ≫ f) : Flat ((BigFppfOver.toScheme B S hS).map g) :=
  hf U V a c g ((isEtale_iff_presheaf_of_yoneda B S hS a).1 ha)
    ((isEtale_iff_presheaf_of_yoneda B S hS c).1 hc) h

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces and `c` a surjective étale morphism to `Y`
from a scheme.  There is a surjective étale morphism to `X ×_Y V` from a scheme. -/
private theorem exists_chart_pullback {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    {V : BigFppfOver B S hS} {c : yoneda.obj V ⟶ Y.1} (hc : IsEtale B S hS c) :
    ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ pullback f.hom c) (g : U ⟶ V),
      IsEtale B S hS a ∧ IsSurjective B S hS a ∧ IsEtale B S hS (a ≫ pullback.fst f.hom c) ∧
        a ≫ pullback.snd f.hom c = yoneda.map g := by
  have hV := isAlgebraicSpace_yoneda B S hS V
  have hP := isAlgebraicSpace_pullback B S hS f.hom c X.2 hV Y.2
  obtain ⟨U, a, ha, has⟩ := exists_isEtale_isSurjective_chart B S hS hP
  exact ⟨U, a, yoneda.preimage (a ≫ pullback.snd f.hom c), ha, has, isEtale_comp B S hS ha
    (isEtale_of_isPullback_of_isAlgebraicSpace B S hS (.of_hasPullback f.hom c) hP X.2 hV Y.2 hc),
    (yoneda.map_preimage _).symm⟩

section Chart

variable {V W W' V' : AlgebraicSpaces B S hS} {q : V ⟶ W} {s : W' ⟶ W} {π₁ : V' ⟶ V} {π₂ : V' ⟶ W'}

/-- Let `V' = V ×_W W'`, and let `V₀ ⟶ W₀` be a morphism of schemes with étale morphisms to `V ⟶ W`
and `X₀` a surjective étale chart of `W' ×_W W₀`.  Then `V₀ ×_{W₀} X₀` is a surjective étale chart
of `V' ×_V V₀`. -/
private theorem exists_chart_pullback_of_isPullback (sq : IsPullback π₁.hom π₂.hom q.hom s.hom)
    {V₀ W₀ X₀ : BigFppfOver B S hS} {c : yoneda.obj W₀ ⟶ W.1} {b : yoneda.obj V₀ ⟶ V.1}
    {g : V₀ ⟶ W₀} (h : b ≫ q.hom = yoneda.map g ≫ c) {x : yoneda.obj X₀ ⟶ pullback s.hom c}
    {k : X₀ ⟶ W₀} (hx : IsEtale B S hS x) (hxs : IsSurjective B S hS x)
    (hxk : x ≫ pullback.snd s.hom c = yoneda.map k) :
    ∃ y : yoneda.obj (pullback g k) ⟶ pullback π₁.hom b,
      IsEtale B S hS y ∧ IsSurjective B S hS y ∧
        y ≫ pullback.snd π₁.hom b = yoneda.map (pullback.fst g k) := by
  have hy := isAlgebraicSpace_yoneda B S hS
  have sq₁ := (IsPullback.of_hasPullback π₁.hom b).paste_horiz sq.flip
  rw [h] at sq₁
  have hw₁ := sq₁.w.trans (Category.assoc _ _ _).symm
  have sq₂ : IsPullback (pullback.lift _ _ hw₁) (pullback.snd π₁.hom b)
      (pullback.snd s.hom c) (yoneda.map g) :=
    .of_right (by rw [pullback.lift_fst]; exact sq₁) (pullback.lift_snd _ _ hw₁)
      (.of_hasPullback s.hom c)
  have sq₃ := (IsPullback.of_hasPullback g k).map yoneda
  rw [← hxk] at sq₃
  have hw := (sq₃.w.trans (Category.assoc _ _ _).symm).symm
  have sq₄ : IsPullback (sq₂.lift _ _ hw) (yoneda.map (pullback.snd g k))
      (pullback.lift _ _ hw₁) x :=
    .of_right (by rw [sq₂.lift_snd]; exact sq₃) (sq₂.lift_fst _ _ hw) sq₂.flip
  have hP := isAlgebraicSpace_pullback B S hS π₁.hom b V'.2 (hy V₀) V.2
  have hP' := isAlgebraicSpace_pullback B S hS s.hom c W'.2 (hy W₀) W.2
  exact ⟨_, isEtale_of_isPullback_of_isAlgebraicSpace B S hS sq₄ (hy _) hP (hy X₀) hP' hx,
    isSurjective_of_isPullback_of_isAlgebraicSpace B S hS (hy _) (hy X₀) hP hP' sq₄.flip hxs,
    sq₂.lift_snd _ _ hw⟩

end Chart

variable {B S hS} in
/-- Let `U ⟶ V ⟶ W` be morphisms of algebraic spaces with `V` and `U` flat over `W`.  Then `U` and
the base change of `V` along a morphism to `W` are Tor independent over `V`. -/
theorem torIndependent_of_isPullback_of_isFlat {U V W W' V' : AlgebraicSpaces B S hS} (p : U ⟶ V)
    {q : V ⟶ W} {s : W' ⟶ W} {π₁ : V' ⟶ V} {π₂ : V' ⟶ W'}
    (sq : IsPullback π₁.hom π₂.hom q.hom s.hom) (hq : IsFlat B S hS q.hom)
    (hpq : IsFlat B S hS (p ≫ q).hom) : TorIndependent V'.2 U.2 V.2 π₁.hom p.hom := by
  have hy := isAlgebraicSpace_yoneda B S hS
  obtain ⟨W₀, c, hc, hcs⟩ := exists_isEtale_isSurjective_chart B S hS W.2
  obtain ⟨V₀, v, g, hv, hvs, hb, hvg⟩ := exists_chart_pullback B S hS q hc
  obtain ⟨X₀, x, k, hx, hxs, -, hxk⟩ := exists_chart_pullback B S hS s hc
  set b := v ≫ pullback.fst q.hom c with hbdef
  have hbs : IsSurjective B S hS b := isSurjective_comp B S hS hvs
    (isSurjective_of_isPullback_of_isAlgebraicSpace B S hS
      (isAlgebraicSpace_pullback B S hS q.hom c V.2 (hy W₀) W.2) (hy W₀) V.2 W.2
      (IsPullback.of_hasPullback q.hom c).flip hcs)
  obtain ⟨U₀, a, l, ha, has, hau, hal⟩ := exists_chart_pullback B S hS p hb
  have hgc : b ≫ q.hom = yoneda.map g ≫ c := by
    rw [hbdef, Category.assoc, pullback.condition, reassoc_of% hvg]
  obtain ⟨y, hye, hys, hyg⟩ := exists_chart_pullback_of_isPullback B S hS sq hgc hx hxs hxk
  have hP := isAlgebraicSpace_pullback B S hS π₁.hom b V'.2 (hy V₀) V.2
  have hP' := isAlgebraicSpace_pullback B S hS p.hom b U.2 (hy V₀) V.2
  have := flat_toScheme_map_of_isFlat B S hS hq hb hc hgc.symm
  have : Flat ((BigFppfOver.toScheme B S hS).map l ≫ (BigFppfOver.toScheme B S hS).map g) := by
    rw [← Functor.map_comp]
    refine flat_toScheme_map_of_isFlat B S hS hpq hau hc ?_
    rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc, ← hgc, ← hal,
      Category.assoc, ← pullback.condition_assoc, Category.assoc]
  exact torIndependent_of_torIndependent_scheme_diagram B S hS (PX := ⟨_, hP⟩) (PY := ⟨_, hP'⟩)
    π₁ p b _ _ _ _ (ObjectProperty.homMk (pullback.fst π₁.hom b)) (pullback.snd π₁.hom b)
    (ObjectProperty.homMk (pullback.fst p.hom b)) (pullback.snd p.hom b) y a (.of_hasPullback _ _)
    (.of_hasPullback _ _) rfl hyg rfl hal hb hbs (isEtale_comp B S hS hye
      (isEtale_of_isPullback_of_isAlgebraicSpace B S hS (.of_hasPullback π₁.hom b) hP V'.2 (hy V₀)
        V.2 hb)) hau hye hys ha has
    (torIndependent_of_isPullback_of_flat
      ((IsPullback.of_hasPullback g k).map (BigFppfOver.toScheme B S hS)))

/-- Let `y : Y' ⟶ B'` and `Z' ⟶ X'` be flat morphisms of algebraic spaces, `Z'` an algebraic space
over `X' ×_{B'} Y'` and `Xb`, `Yb` the base changes of `X'`, `Y'` along a morphism `Bb ⟶ B'`.  Then
`Xb ×_{Bb} Yb` and `Z'` are Tor independent over `X' ×_{B'} Y'`. -/
@[stacks 0CTQ]
theorem torIndependent_baseChange_product_of_isFlat
    {Bb B' X' Y' Z' Xb Yb P P' : AlgebraicSpaces B S hS}
    {bb : Bb ⟶ B'} {x : X' ⟶ B'} {y : Y' ⟶ B'} {zx : Z' ⟶ X'}
    {xX' : Xb ⟶ X'} {xB : Xb ⟶ Bb} (sqX : IsPullback xX'.hom xB.hom x.hom bb.hom)
    {yY' : Yb ⟶ Y'} {yB : Yb ⟶ Bb} (sqY : IsPullback yY'.hom yB.hom y.hom bb.hom)
    {pXb : P ⟶ Xb} {pYb : P ⟶ Yb} (sqP : IsPullback pXb.hom pYb.hom xB.hom yB.hom)
    {p'X : P' ⟶ X'} {p'Y : P' ⟶ Y'} (sqP' : IsPullback p'X.hom p'Y.hom x.hom y.hom)
    (pp' : P ⟶ P') (hpp'X : pp' ≫ p'X = pXb ≫ xX') (hpp'Y : pp' ≫ p'Y = pYb ≫ yY')
    (zp' : Z' ⟶ P') (hzp'X : zp' ≫ p'X = zx)
    (hy : IsFlat B S hS y.hom) (hzx : IsFlat B S hS zx.hom) :
    TorIndependent P.2 Z'.2 P'.2 pp'.hom zp'.hom := by
  have sq := sqP.flip.paste_horiz sqY
  rw [← sqX.w, ← show pp'.hom ≫ p'Y.hom = pYb.hom ≫ yY'.hom from
    congrArg InducedCategory.Hom.hom hpp'Y] at sq
  exact torIndependent_of_isPullback_of_isFlat zp'
    (.of_right sq (congrArg InducedCategory.Hom.hom hpp'X) sqP'.flip)
    (isFlat_of_isPullback_of_isAlgebraicSpace B S hS sqP' Y'.2 B'.2 hy) (hzp'X ▸ hzx)

end Space

end AlgebraicGeometry
