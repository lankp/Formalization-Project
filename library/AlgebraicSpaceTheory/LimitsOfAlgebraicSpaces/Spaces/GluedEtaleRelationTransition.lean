/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GluedEtaleRelationTransition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.OpenImmersionPushout

/-!
# The cartesian transition square of a glued étale relation

Let `v : V ⟶ V'` be a morphism of schemes, `W' ⊆ V'` an open subscheme with inverse image `W ⊆ V`,
and `Q ⟶ W` the base change of a morphism `Q' ⟶ W'` with a section that is an open immersion.  Let
`R` be `V` glued to `Q` along `W`, with the source map `R ⟶ V` that is the identity on `V` and the
projection on `Q`, and let `R'` be the same for `V'` and `Q'`.  Then `R` is the base change of `R'`
along `v`.

In the proof of absolute Noetherian approximation for algebraic spaces, `Q = W ×_U W`, the section
is the diagonal, and `R` is an étale equivalence relation on `V`.

## Main results

* `AlgebraicGeometry.isPushout_of_isPullback_of_jointly_surjective`: a cartesian square of open
  immersions with jointly surjective legs is a pushout.
* `AlgebraicGeometry.isPullback_of_isPushout_of_isOpenImmersion`: a pushout of open immersions is
  cartesian.
* `AlgebraicGeometry.isPullback_gluedRelationSource_of_isPullback`: the transition square is
  cartesian.

## References

* [Stacks Project, Tag 07SV](https://stacks.math.columbia.edu/tag/07SV)
* [Stacks Project, Tag 01JA](https://stacks.math.columbia.edu/tag/01JA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u

namespace AlgebraicGeometry

section Pushout

variable {W X Y P : Scheme.{u}} {f : W ⟶ X} {g : W ⟶ Y}
  [IsOpenImmersion f] [IsOpenImmersion g] {a : X ⟶ P} {b : Y ⟶ P}

private lemma pushout_inl_comp_isoPushout_inv (h : IsPushout f g a b) :
    pushout.inl f g ≫ h.isoPushout.inv = a := by
  rw [← h.inl_isoPushout_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma pushout_inr_comp_isoPushout_inv (h : IsPushout f g a b) :
    pushout.inr f g ≫ h.isoPushout.inv = b := by
  rw [← h.inr_isoPushout_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A leg of a pushout square of a span of open immersions of schemes is an open immersion. -/
lemma isOpenImmersion_inl_of_isPushout (h : IsPushout f g a b) : IsOpenImmersion a := by
  rw [← pushout_inl_comp_isoPushout_inv h]
  infer_instance

/-- A leg of a pushout square of a span of open immersions of schemes is an open immersion. -/
lemma isOpenImmersion_inr_of_isPushout (h : IsPushout f g a b) : IsOpenImmersion b := by
  rw [← pushout_inr_comp_isoPushout_inv h]
  infer_instance

/-- A pushout square of a span of open immersions of schemes is also cartesian: the vertex of
the span is the intersection of the two charts. -/
lemma isPullback_of_isPushout_of_isOpenImmersion (h : IsPushout f g a b) :
    IsPullback f g a b :=
  (isPullback_pushout_inl_inr f g).of_iso (Iso.refl W) (Iso.refl X) (Iso.refl Y)
    h.isoPushout.symm (by simp) (by simp)
    (by simp) (by simp)

/-- The two legs of a pushout square of a span of open immersions of schemes are jointly
surjective. -/
lemma exists_eq_of_isPushout_of_isOpenImmersion (h : IsPushout f g a b) (x : P) :
    (∃ y, a y = x) ∨ (∃ y, b y = x) := by
  have hx : h.isoPushout.hom x ∈
      (pushout.inl f g).opensRange ⊔ (pushout.inr f g).opensRange := by
    rw [opensRange_pushout_inl_sup_opensRange_pushout_inr f g]
    trivial
  have hinj : Function.Injective h.isoPushout.hom := h.isoPushout.hom.homeomorph.injective
  refine hx.imp (fun ⟨y, hy⟩ ↦ ⟨y, hinj ?_⟩) fun ⟨y, hy⟩ ↦ ⟨y, hinj ?_⟩
  · rw [← hy, ← h.inl_isoPushout_hom, Scheme.Hom.comp_apply]
  · rw [← hy, ← h.inr_isoPushout_hom, Scheme.Hom.comp_apply]

/-- The binary open cover of a scheme given by two jointly surjective open immersions. -/
private def binaryOpenCover {A B R : Scheme.{u}} (p : A ⟶ R) (q : B ⟶ R)
    [IsOpenImmersion p] [IsOpenImmersion q]
    (h : ∀ x : R, (∃ y, p y = x) ∨ (∃ y, q y = x)) : R.OpenCover where
  I₀ := Bool
  X i := if i then A else B
  f i := by cases i <;> dsimp <;> assumption
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ by cases i <;> dsimp <;> infer_instance⟩
    rcases h x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨true, y, rfl⟩, ⟨false, y, rfl⟩]

omit [IsOpenImmersion f] [IsOpenImmersion g] in
/-- A cartesian square of open immersions of schemes whose legs are jointly surjective is a
pushout square: the target is glued from the two charts along their intersection. -/
lemma isPushout_of_isPullback_of_jointly_surjective {a : X ⟶ P} {b : Y ⟶ P}
    [IsOpenImmersion a] [IsOpenImmersion b] (hp : IsPullback f g a b)
    (hc : ∀ x : P, (∃ y, a y = x) ∨ (∃ y, b y = x)) :
    IsPushout f g a b := by
  let C := binaryOpenCover a b hc
  have compatible {T : Scheme.{u}} (x : X ⟶ T) (y : Y ⟶ T) (h : f ≫ x = g ≫ y) :
      ∀ i j, pullback.fst (C.f i) (C.f j) ≫
        (show C.X i ⟶ T from by cases i <;> dsimp [C, binaryOpenCover] <;> assumption) =
      pullback.snd (C.f i) (C.f j) ≫
        (show C.X j ⟶ T from by cases j <;> dsimp [C, binaryOpenCover] <;> assumption) := by
    intro i j
    cases i <;> cases j
    · change pullback.fst b b ≫ y = pullback.snd b b ≫ y
      rw [(cancel_mono _).mp (pullback.condition (f := _) (g := _))]
    · change pullback.fst b a ≫ y = pullback.snd b a ≫ x
      rw [← hp.flip.isoPullback_inv_fst, ← hp.flip.isoPullback_inv_snd]
      simpa only [Category.assoc] using congrArg (hp.flip.isoPullback.inv ≫ ·) h.symm
    · change pullback.fst a b ≫ x = pullback.snd a b ≫ y
      rw [← hp.isoPullback_inv_fst, ← hp.isoPullback_inv_snd]
      simpa only [Category.assoc] using congrArg (hp.isoPullback.inv ≫ ·) h
    · change pullback.fst a a ≫ x = pullback.snd a a ≫ x
      rw [(cancel_mono _).mp (pullback.condition (f := _) (g := _))]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hp.w
    (fun s ↦ C.glueMorphisms _ (compatible s.inl s.inr s.condition)) ?_ ?_ ?_)
  · exact fun s ↦ C.ι_glueMorphisms _ _ true
  · exact fun s ↦ C.ι_glueMorphisms _ _ false
  · intro s m hm₀ hm₁
    refine C.hom_ext _ _ fun i ↦ ?_
    rw [C.ι_glueMorphisms]
    cases i
    exacts [hm₁, hm₀]

end Pushout

section Glued

/-- In a cartesian square whose two vertical arrows are open immersions, the image of the
upper one is the inverse image of the image of the lower one. -/
private lemma range_eq_preimage_base_of_isPullback
    {A B X Y : Scheme.{u}} {f : A ⟶ B} {iA : A ⟶ X} {iB : B ⟶ Y} {g : X ⟶ Y}
    [IsOpenImmersion iA] [IsOpenImmersion iB] (h : IsPullback f iA iB g) :
    g.base ⁻¹' Set.range iB.base = Set.range iA.base := by
  have hr : iA.opensRange = g ⁻¹ᵁ iB.opensRange := by
    simpa using IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h (⊤ : B.Opens)
  simpa [Scheme.Hom.coe_opensRange] using (congrArg (fun O : X.Opens ↦ (O : Set X)) hr).symm

variable {U U' V V' W W' Q Q' R R' : Scheme.{u}}

/-- If `c` is an open immersion into `R'` and `l` lifts `m ≫ c` and `e` to the pullback of `s'`
and `v`, with the outer square cartesian, then `l` is the base change of `c`: it is an open
immersion, and its range is the inverse image of the range of `c`. -/
private lemma isPullback_lift_of_isPullback_comp {X X' V V' R' : Scheme.{u}}
    {s' : R' ⟶ V'} {v : V ⟶ V'} {m : X ⟶ X'} {c : X' ⟶ R'} {e : X ⟶ V}
    {l : X ⟶ pullback s' v} [IsOpenImmersion c] (h₁ : l ≫ pullback.fst s' v = m ≫ c)
    (h₂ : l ≫ pullback.snd s' v = e) (H : IsPullback m e (c ≫ s') v) :
    IsPullback m l c (pullback.fst s' v) ∧ IsOpenImmersion l ∧
      ∀ x, (∃ y, c y = pullback.fst s' v x) → ∃ y, l y = x := by
  have hpb : IsPullback m l c (pullback.fst s' v) := by
    rw [← h₂] at H
    exact H.of_bot h₁.symm (IsPullback.of_hasPullback s' v)
  have hl : IsOpenImmersion l := MorphismProperty.of_isPullback hpb inferInstance
  exact ⟨hpb, hl, fun x hx ↦ (range_eq_preimage_base_of_isPullback hpb).subset hx⟩

/-- Glueing commutes with the base change along `v`: morphisms from `V` and from `Q` to
`R' ×_{V'} V` that lift those to `R'` and to `V` exhibit it as `V` glued to `Q` along `W`. -/
private lemma isPushout_pullback_of_isPullback
    {v : V ⟶ V'} {k : W ⟶ W'} {j : W ⟶ V} {j' : W' ⟶ V'} [IsOpenImmersion j']
    {p : Q ⟶ W} {p' : Q' ⟶ W'} {d : W ⟶ Q} {d' : W' ⟶ Q'} [IsOpenImmersion d']
    {q : Q ⟶ Q'} (hj : IsPullback k j j' v) (hQ : IsPullback q p p' k)
    (hd : d ≫ p = 𝟙 W) (hdq : d ≫ q = k ≫ d')
    {a' : V' ⟶ R'} {b' : Q' ⟶ R'} (hR' : IsPushout j' d' a' b')
    {s' : R' ⟶ V'} (hsa' : a' ≫ s' = 𝟙 V') (hsb' : b' ≫ s' = p' ≫ j')
    {x : V ⟶ pullback s' v} {y : Q ⟶ pullback s' v}
    (hx₁ : x ≫ pullback.fst s' v = v ≫ a') (hx₂ : x ≫ pullback.snd s' v = 𝟙 V)
    (hy₁ : y ≫ pullback.fst s' v = q ≫ b') (hy₂ : y ≫ pullback.snd s' v = p ≫ j) :
    IsPushout j d x y := by
  have := isOpenImmersion_inl_of_isPushout hR'
  have := isOpenImmersion_inr_of_isPushout hR'
  obtain ⟨-, _, hxc⟩ := isPullback_lift_of_isPullback_comp hx₁ hx₂
    (hsa' ▸ IsPullback.of_vert_isIso ⟨by simp⟩)
  obtain ⟨hy, _, hyc⟩ := isPullback_lift_of_isPullback_comp hy₁ hy₂ (hsb' ▸ hQ.paste_vert hj)
  have hw : j ≫ x = d ≫ y := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, hx₁, hy₁]
      rw [← reassoc_of% hj.w, reassoc_of% hdq, hR'.w]
    · simp [hx₂, hy₂, reassoc_of% hd]
  have H : IsPullback (d ≫ q) j b' (x ≫ pullback.fst s' v) := by
    rw [hdq, hx₁]
    exact hj.paste_horiz (isPullback_of_isPushout_of_isOpenImmersion hR').flip
  exact isPushout_of_isPullback_of_jointly_surjective (H.of_right hw.symm hy).flip fun z ↦
    (exists_eq_of_isPushout_of_isOpenImmersion hR' (pullback.fst s' v z)).imp (hxc z) (hyc z)

/-- Let `W ⊆ V` be the inverse image of an open subscheme `W' ⊆ V'` under `v : V ⟶ V'`, and let `Q`
be the base change to `W` of `p' : Q' ⟶ W'`, with compatible sections `d` and `d'`.  Let `R` be `V`
glued to `Q` along `W`, and `R'` be `V'` glued to `Q'` along `W'`, with the source maps `s` and `s'`
that are the identity on `V` and `V'` and the projection on `Q` and `Q'`.  Then the square

```
R  --r-->  R'
|          |
s          s'
v          v
V  --v-->  V'
```

is cartesian. -/
@[stacks 07SV "the displayed square is cartesian, for any base-changed fibre square over W"]
theorem isPullback_gluedRelationSource_of_isPullback
    {v : V ⟶ V'} {k : W ⟶ W'} {j : W ⟶ V} {j' : W' ⟶ V'} [IsOpenImmersion j']
    {p : Q ⟶ W} {p' : Q' ⟶ W'} {d : W ⟶ Q} {d' : W' ⟶ Q'} [IsOpenImmersion d']
    {q : Q ⟶ Q'} (hj : IsPullback k j j' v) (hQ : IsPullback q p p' k)
    (hd : d ≫ p = 𝟙 W) (hdq : d ≫ q = k ≫ d')
    {a : V ⟶ R} {b : Q ⟶ R} {a' : V' ⟶ R'} {b' : Q' ⟶ R'}
    (hR : IsPushout j d a b) (hR' : IsPushout j' d' a' b')
    {s : R ⟶ V} (hsa : a ≫ s = 𝟙 V) (hsb : b ≫ s = p ≫ j)
    {s' : R' ⟶ V'} (hsa' : a' ≫ s' = 𝟙 V') (hsb' : b' ≫ s' = p' ≫ j')
    {r : R ⟶ R'} (hra : a ≫ r = v ≫ a') (hrb : b ≫ r = q ≫ b') :
    IsPullback r s s' v := by
  have hw : r ≫ s' = s ≫ v := hR.hom_ext (by simp [reassoc_of% hra, reassoc_of% hsa, hsa'])
    (by simpa [reassoc_of% hrb, reassoc_of% hsb, hsb'] using (hQ.paste_vert hj).w)
  have hP : IsPushout j d (a ≫ pullback.lift r s hw) (b ≫ pullback.lift r s hw) :=
    isPushout_pullback_of_isPullback hj hQ hd hdq hR' hsa' hsb' (by simpa) (by simpa) (by simpa)
      (by simpa)
  have : IsIso (pullback.lift r s hw) := by
    convert (hR.isoIsPushout _ _ hP).isIso_hom
    exact hR.hom_ext (by simp) (by simp)
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso (pullback.lift r s hw)) (by simp) (by simp)

end Glued

end AlgebraicGeometry

end
