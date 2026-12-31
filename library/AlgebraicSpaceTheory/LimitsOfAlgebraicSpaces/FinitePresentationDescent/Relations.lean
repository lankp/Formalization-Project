/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.Morphisms
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.Quotient
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation

/-!
# Equivalence relations over a stage

A pair of morphisms `s, t : R ⟶ W` over `D i` whose base change to the limit of `D` is an
equivalence relation is one after base change to a stage; the quotient there has a prescribed base
change to the limit.

## Main definitions

* `AlgebraicGeometry.Space.IsEquivalenceRelationAfter`: `(s, t)` is an equivalence relation after
  base change along a morphism.

## Main results

* `AlgebraicGeometry.Space.isEquivalenceRelationAfter_of_kernelPair`: a pair whose base change is a
  kernel pair.
* `AlgebraicGeometry.Space.exists_isEquivalenceRelationAfter`: descent from the limit to a stage.
* `AlgebraicGeometry.Space.exists_overPullback_iso_of_isEquivalenceRelationAfter`: the quotient.

## References

* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Equivalence relations after a base change -/

section Category

variable {C : Type*} [Category* C] {R W T T' T'' : C}

/-- The pair `s, t : R ⟶ W` over `T` is an equivalence relation after base change along
`p : T' ⟶ T`, on points. -/
structure IsEquivalenceRelationAfter (s t : R ⟶ W) (ω : W ⟶ T) (p : T' ⟶ T) : Prop where
  /-- It is reflexive. -/
  refl : ∀ {A : C} (x : A ⟶ W) (y : A ⟶ T'), x ≫ ω = y ≫ p → ∃ v : A ⟶ R, v ≫ s = x ∧ v ≫ t = x
  /-- It is symmetric. -/
  symm : ∀ {A : C} (x : A ⟶ R) (y : A ⟶ T'), x ≫ s ≫ ω = y ≫ p →
    ∃ v : A ⟶ R, v ≫ s = x ≫ t ∧ v ≫ t = x ≫ s
  /-- It is transitive. -/
  trans : ∀ {A : C} (x x' : A ⟶ R) (y : A ⟶ T'), x ≫ s ≫ ω = y ≫ p → x ≫ t = x' ≫ s →
    ∃ v : A ⟶ R, v ≫ s = x ≫ s ∧ v ≫ t = x' ≫ t
  /-- It is jointly monic. -/
  ext : ∀ {A : C} (x x' : A ⟶ R) (y : A ⟶ T'), x ≫ s ≫ ω = y ≫ p → x ≫ s = x' ≫ s →
    x ≫ t = x' ≫ t → x = x'

variable {s t : R ⟶ W} {ω : W ⟶ T} {p : T' ⟶ T}

/-- An equivalence relation after base change along `p` is one after base change along `q ≫ p`. -/
theorem IsEquivalenceRelationAfter.precomp (h : IsEquivalenceRelationAfter s t ω p) (q : T'' ⟶ T') :
    IsEquivalenceRelationAfter s t ω (q ≫ p) where
  refl x y hx := h.refl x (y ≫ q) (by rw [hx, Category.assoc])
  symm x y hx := h.symm x (y ≫ q) (by rw [hx, Category.assoc])
  trans x x' y hx := h.trans x x' (y ≫ q) (by rw [hx, Category.assoc])
  ext x x' y hx := h.ext x x' (y ≫ q) (by rw [hx, Category.assoc])

variable {K W' Y L : C} {w : W' ⟶ Y} {k₁ k₂ : K ⟶ W'} {u : Y ⟶ T'} {a : W' ⟶ W} {b : K ⟶ R}

/-- Let the base change of `(s, t)` along `p` be the kernel pair of `w`. Two points of the base
change of `W` are related if and only if they agree after `w`. -/
theorem exists_comp_eq_iff_of_kernelPair (hK : IsPullback k₁ k₂ w w)
    (ha : IsPullback a (w ≫ u) ω p) (hb : IsPullback b (k₁ ≫ w ≫ u) (s ≫ ω) p)
    (hs : b ≫ s = k₁ ≫ a) (ht : b ≫ t = k₂ ≫ a) {A : C} (x₁ x₂ : A ⟶ W')
    (hx : x₁ ≫ w ≫ u = x₂ ≫ w ≫ u) :
    (∃ v : A ⟶ R, v ≫ s = x₁ ≫ a ∧ v ≫ t = x₂ ≫ a) ↔ x₁ ≫ w = x₂ ≫ w := by
  constructor
  · rintro ⟨v, hv₁, hv₂⟩
    let κ := hb.lift v (x₁ ≫ w ≫ u) (by rw [reassoc_of% hv₁, ha.w]; simp only [Category.assoc])
    have hκ : κ ≫ b = v := hb.lift_fst _ _ _
    have hκ' : κ ≫ k₁ ≫ w ≫ u = x₁ ≫ w ≫ u := hb.lift_snd _ _ _
    have h₁ : κ ≫ k₁ = x₁ := ha.hom_ext (by rw [Category.assoc, ← hs, reassoc_of% hκ, hv₁])
      (by rw [Category.assoc, hκ'])
    have h₂ : κ ≫ k₂ = x₂ := ha.hom_ext (by rw [Category.assoc, ← ht, reassoc_of% hκ, hv₂])
      (by rw [Category.assoc, ← reassoc_of% hK.w, hκ', hx])
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, hK.w]
  · intro h
    refine ⟨hK.lift x₁ x₂ h ≫ b, ?_, ?_⟩
    · rw [Category.assoc, hs, hK.lift_fst_assoc]
    · rw [Category.assoc, ht, hK.lift_snd_assoc]

/-- A pair whose base change along `p` is a kernel pair is an equivalence relation after base
change along `p`. -/
theorem isEquivalenceRelationAfter_of_kernelPair (hst : s ≫ ω = t ≫ ω)
    (hK : IsPullback k₁ k₂ w w) (ha : IsPullback a (w ≫ u) ω p)
    (hb : IsPullback b (k₁ ≫ w ≫ u) (s ≫ ω) p) (hs : b ≫ s = k₁ ≫ a) (ht : b ≫ t = k₂ ≫ a) :
    IsEquivalenceRelationAfter s t ω p := by
  have key {A : C} (x₁ x₂ : A ⟶ W) (y : A ⟶ T') (h₁ : x₁ ≫ ω = y ≫ p) (h₂ : x₂ ≫ ω = y ≫ p) :
      (∃ v : A ⟶ R, v ≫ s = x₁ ∧ v ≫ t = x₂) ↔ ha.lift x₁ y h₁ ≫ w = ha.lift x₂ y h₂ ≫ w := by
    simpa only [ha.lift_fst] using exists_comp_eq_iff_of_kernelPair hK ha hb hs ht
      (ha.lift x₁ y h₁) (ha.lift x₂ y h₂) (by rw [ha.lift_snd, ha.lift_snd])
  have hs' {A : C} (x : A ⟶ R) (y : A ⟶ T') (h : x ≫ s ≫ ω = y ≫ p) :
      (x ≫ s) ≫ ω = y ≫ p := by rw [Category.assoc, h]
  have ht' {A : C} (x : A ⟶ R) (y : A ⟶ T') (h : x ≫ s ≫ ω = y ≫ p) :
      (x ≫ t) ≫ ω = y ≫ p := by rw [Category.assoc, ← hst, h]
  refine ⟨fun x y h ↦ (key x x y h h).mpr rfl, fun x y h ↦ ?_, fun x x' y h hxx' ↦ ?_,
    fun x x' y h h₁ h₂ ↦ ?_⟩
  · exact (key _ _ y (ht' x y h) (hs' x y h)).mpr
      ((key _ _ y (hs' x y h) (ht' x y h)).mp ⟨x, rfl, rfl⟩).symm
  · have h' : x' ≫ s ≫ ω = y ≫ p := by
      rw [← Category.assoc, ← hxx', Category.assoc, ← hst, h]
    exact (key _ _ y (hs' x y h) (ht' x' y h')).mpr
      (((key _ _ y (hs' x y h) (ht' x y h)).mp ⟨x, rfl, rfl⟩).trans
        ((key _ _ y (ht' x y h) (ht' x' y h')).mp ⟨x', hxx'.symm, rfl⟩))
  · have h' : x' ≫ s ≫ ω = y ≫ p := by rw [← reassoc_of% h₁, h]
    have hκ : hb.lift x y h = hb.lift x' y h' := by
      refine hK.hom_ext (ha.hom_ext ?_ ?_) (ha.hom_ext ?_ ?_)
      · simp only [Category.assoc, ← hs, hb.lift_fst_assoc, h₁]
      · simp only [Category.assoc, hb.lift_snd]
      · simp only [Category.assoc, ← ht, hb.lift_fst_assoc, h₂]
      · simp only [Category.assoc, ← reassoc_of% hK.w, hb.lift_snd]
    rw [← hb.lift_fst x y h, hκ, hb.lift_fst]

end Category

/-! ### Descent to a stage -/

section Descent

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {I : Type u} [Category.{u} I]
  [IsCofiltered I] {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i : I}
  (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
  (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
  (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
  (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))
  (hconv : SiteContainsBaseChangeLimits B S hS D) (hDlim : IsAlgebraicSpace B S hS (limit D))
  {R W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hR : IsAlgebraicSpace B S hS R)
  (hW : IsAlgebraicSpace B S hS W) {s t : R ⟶ W} {ω : W ⟶ D.obj i}

omit [IsCofiltered I] in
/-- Two composable transition morphisms on a point of the later stage. -/
theorem comp_eq_comp_map_left {j k : Over i} (a : k ⟶ j)
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {x : A ⟶ D.obj i} {y : A ⟶ D.obj k.left}
    (h : x = y ≫ D.map k.hom) : x = (y ≫ D.map a.left) ≫ D.map j.hom := by
  rw [Category.assoc, ← D.map_comp, Over.w a, h]

include hD hAffine hQc hQs hconv hDlim hR hW in
/-- Let `a, b : A ⟶ W` be over `D i`. A morphism from the base change of `A` to the limit to `R`
that lifts `(a, b)` along `(s, t)` gives such lifts on the points of a stage. -/
theorem exists_forall_exists_lift (hs : IsLocallyOfFinitePresentation B S hS (s ≫ ω))
    (hω : IsLocallyOfFinitePresentation B S hS ω) (hst : s ≫ ω = t ≫ ω)
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hA : IsAlgebraicSpace B S hS A)
    (hAqc : IsQuasiCompactSpace B S hS A) (hAqs : IsAbsolutelyQuasiSeparated B S hS A)
    (r : A ⟶ D.obj i) (a b : A ⟶ W) (ha : a ≫ ω = r) (hb : b ≫ ω = r)
    (v : pullback r (limit.π D i) ⟶ R) (hv₁ : v ≫ s = pullback.fst _ _ ≫ a)
    (hv₂ : v ≫ t = pullback.fst _ _ ≫ b) :
    ∃ j : Over i, ∀ {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x : T ⟶ A) (y : T ⟶ D.obj j.left),
      x ≫ r = y ≫ D.map j.hom → ∃ v : T ⟶ R, v ≫ s = x ≫ a ∧ v ≫ t = x ≫ b := by
  have hqc {j : I} (e : j ⟶ i) : IsQuasiCompactSpace B S hS (pullback r (D.map e)) :=
    isQuasiCompactSpace_pullback B S hS r (D.map e) hA (hD i) hAqc (hQc j) (hQs i)
  obtain ⟨j, e, g, hg, hgv⟩ := exists_pullbackToStage_comp_eq hD hAffine hconv hQs hDlim hA
    hAqc hAqs hR r (s ≫ ω) hs v (by rw [reassoc_of% hv₁, ha])
  obtain ⟨k, e₁, h₁⟩ := exists_pullbackTransition_comp_eq hD hAffine hconv hA hW r e (hqc e) ω hω
    (g ≫ s) (pullback.fst _ _ ≫ a) (by rw [Category.assoc, hg]) (by rw [Category.assoc, ha])
    (by rw [reassoc_of% hgv, hv₁, pullbackToStage_fst_assoc])
  obtain ⟨l, e₂, h₂⟩ := exists_pullbackTransition_comp_eq hD hAffine hconv hA hW r (e₁ ≫ e)
    (hqc _) ω hω (pullbackTransition r e e₁ ≫ g ≫ t) (pullback.fst _ _ ≫ b)
    (by rw [Category.assoc, Category.assoc, ← hst, hg, pullbackTransition_fst_assoc])
    (by rw [Category.assoc, hb])
    (by rw [pullbackToStage_comp_pullbackTransition_assoc, reassoc_of% hgv, hv₂,
      pullbackToStage_fst_assoc])
  refine ⟨Over.mk (e₂ ≫ e₁ ≫ e), fun x y h ↦ ⟨pullback.lift x y h ≫
    pullbackTransition r (e₁ ≫ e) e₂ ≫ pullbackTransition r e e₁ ≫ g, ?_, ?_⟩⟩
  · simp only [Category.assoc, h₁, pullbackTransition_fst_assoc]
    exact pullback.lift_fst_assoc _ _ _ _
  · simp only [Category.assoc, h₂, pullbackTransition_fst_assoc]
    exact pullback.lift_fst_assoc _ _ _ _

/-- Four stages have a common later stage. -/
theorem exists_common_stage (j₁ j₂ j₃ j₄ : Over i) :
    ∃ (k : Over i) (_ : k ⟶ j₁) (_ : k ⟶ j₂) (_ : k ⟶ j₃) (_ : k ⟶ j₄), True :=
  ⟨IsCofiltered.min (IsCofiltered.min j₁ j₂) (IsCofiltered.min j₃ j₄),
    IsCofiltered.minToLeft _ _ ≫ IsCofiltered.minToLeft _ _,
    IsCofiltered.minToLeft _ _ ≫ IsCofiltered.minToRight _ _,
    IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToLeft _ _,
    IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToRight _ _, trivial⟩

include hD hAffine hconv hR hW in
/-- If `(s, t)` is jointly monic over the limit, it is so on the points of a stage. -/
theorem exists_forall_ext (hRqc : IsQuasiCompactSpace B S hS R)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W)
    (hs : IsLocallyOfFinitePresentation B S hS (s ≫ ω)) (hst : s ≫ ω = t ≫ ω)
    (h : ∀ {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x x' : A ⟶ R) (y : A ⟶ limit D),
      x ≫ s ≫ ω = y ≫ limit.π D i → x ≫ s = x' ≫ s → x ≫ t = x' ≫ t → x = x') :
    ∃ j : Over i, ∀ {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x x' : A ⟶ R) (y : A ⟶ D.obj j.left),
      x ≫ s ≫ ω = y ≫ D.map j.hom → x ≫ s = x' ≫ s → x ≫ t = x' ≫ t → x = x' := by
  let ψ : R ⟶ pullback ω ω := pullback.lift s t hst
  have hψ : pullback.fst ψ ψ ≫ s = pullback.snd ψ ψ ≫ s := by
    simpa only [ψ, Category.assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst ω ω) (pullback.condition (f := ψ) (g := ψ))
  have hψ' : pullback.fst ψ ψ ≫ t = pullback.snd ψ ψ ≫ t := by
    simpa only [ψ, Category.assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd ω ω) (pullback.condition (f := ψ) (g := ψ))
  have hψ₁ : ψ ≫ pullback.fst ω ω = s := pullback.lift_fst _ _ _
  have hψ₂ : ψ ≫ pullback.snd ω ω = t := pullback.lift_snd _ _ _
  have hWW := isAlgebraicSpace_pullback B S hS ω ω hW hW (hD i)
  obtain ⟨j, e, he⟩ := exists_fst_comp_eq hD hAffine hconv
    (isAlgebraicSpace_pullback B S hS ψ ψ hR hR hWW)
    (isQuasiCompactSpace_pullback B S hS ψ ψ hR hWW hRqc hRqc
      (isAbsolutelyQuasiSeparated_pullback B S hS ω ω hW hW (hD i) hWqs hWqs))
    hR (hD i) (pullback.fst ψ ψ ≫ s ≫ ω) (𝟙 _) (s ≫ ω) hs (pullback.fst ψ ψ) (pullback.snd ψ ψ)
    (Category.comp_id _).symm (by rw [Category.comp_id, ← reassoc_of% hψ])
    (h _ _ (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
      (by rw [Category.assoc, hψ, Category.assoc]) (by rw [Category.assoc, hψ', Category.assoc]))
  refine ⟨Over.mk e, fun x x' y hy h₁ h₂ ↦ ?_⟩
  let z : _ ⟶ pullback ψ ψ := pullback.lift x x' (pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, hψ₁, h₁])
    (by rw [Category.assoc, Category.assoc, hψ₂, h₂]))
  have := congrArg (pullback.lift (f := pullback.fst ψ ψ ≫ s ≫ ω) (g := D.map e) z y
    (by rw [pullback.lift_fst_assoc]; exact hy) ≫ ·) he
  simpa only [z, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd] using this

include hD hAffine hQc hQs hconv hDlim hR hW in
/-- If `(s, t)` is transitive over the limit, it is so on the points of a stage. -/
theorem exists_forall_trans (hs : IsLocallyOfFinitePresentation B S hS (s ≫ ω))
    (hω : IsLocallyOfFinitePresentation B S hS ω) (hst : s ≫ ω = t ≫ ω)
    (hRqc : IsQuasiCompactSpace B S hS R) (hRqs : IsAbsolutelyQuasiSeparated B S hS R)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W)
    (h : IsEquivalenceRelationAfter s t ω (limit.π D i)) :
    ∃ j : Over i, ∀ {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x x' : A ⟶ R) (y : A ⟶ D.obj j.left),
      x ≫ s ≫ ω = y ≫ D.map j.hom → x ≫ t = x' ≫ s →
      ∃ v : A ⟶ R, v ≫ s = x ≫ s ∧ v ≫ t = x' ≫ t := by
  let r := pullback.fst t s ≫ s ≫ ω
  obtain ⟨v, hv, hv'⟩ := h.trans (pullback.fst r (limit.π D i) ≫ pullback.fst t s)
    (pullback.fst r (limit.π D i) ≫ pullback.snd t s) _
    (by rw [Category.assoc]; exact pullback.condition)
    (by rw [Category.assoc, Category.assoc, pullback.condition])
  obtain ⟨j, hj⟩ := exists_forall_exists_lift hD hAffine hQc hQs hconv hDlim hR hW hs hω hst
    (isAlgebraicSpace_pullback B S hS t s hR hR hW)
    (isQuasiCompactSpace_pullback B S hS t s hR hW hRqc hRqc hWqs)
    (isAbsolutelyQuasiSeparated_pullback B S hS t s hR hR hW hRqs hRqs)
    r (pullback.fst t s ≫ s) (pullback.snd t s ≫ t) (Category.assoc _ _ _)
    (by rw [Category.assoc, ← hst, ← pullback.condition_assoc, ← hst])
    v (by rw [hv, Category.assoc]) (by rw [hv', Category.assoc])
  refine ⟨j, fun x x' y hx hxx' ↦ ?_⟩
  simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
    hj (pullback.lift x x' hxx') y (by rw [pullback.lift_fst_assoc, hx])

include hD hAffine hQc hQs hconv hDlim hR hW in
/-- Let `s, t : R ⟶ W` be morphisms between algebraic spaces of finite presentation over `D i`. If
they are an equivalence relation after base change to the limit, then they are one after base
change to a stage. -/
theorem exists_isEquivalenceRelationAfter (hs : IsFinitePresentation B S hS (s ≫ ω))
    (hω : IsFinitePresentation B S hS ω) (hst : s ≫ ω = t ≫ ω)
    (h : IsEquivalenceRelationAfter s t ω (limit.π D i)) :
    ∃ j : Over i, IsEquivalenceRelationAfter s t ω (D.map j.hom) := by
  have hRqc := isQuasiCompactSpace_of_isFinitePresentation B S hS _ (hD i) (hQc i) hs
  have hRqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hR (hQs i) hs.2.2
  have hWqc := isQuasiCompactSpace_of_isFinitePresentation B S hS _ (hD i) (hQc i) hω
  have hWqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hW (hQs i) hω.2.2
  obtain ⟨v₁, hv₁, hv₁'⟩ := h.refl (pullback.fst ω (limit.π D i)) _ pullback.condition
  obtain ⟨v₂, hv₂, hv₂'⟩ := h.symm (pullback.fst (s ≫ ω) (limit.π D i)) _ pullback.condition
  obtain ⟨j₁, h₁⟩ := exists_forall_exists_lift hD hAffine hQc hQs hconv hDlim hR hW hs.1 hω.1
    hst hW hWqc hWqs ω (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) v₁
    (hv₁.trans (Category.comp_id _).symm) (hv₁'.trans (Category.comp_id _).symm)
  obtain ⟨j₂, h₂⟩ := exists_forall_exists_lift hD hAffine hQc hQs hconv hDlim hR hW hs.1 hω.1
    hst hR hRqc hRqs (s ≫ ω) t s hst.symm rfl v₂ hv₂ hv₂'
  obtain ⟨j₃, h₃⟩ := exists_forall_trans hD hAffine hQc hQs hconv hDlim hR hW hs.1 hω.1 hst
    hRqc hRqs hWqs h
  obtain ⟨j₄, h₄⟩ := exists_forall_ext hD hAffine hconv hR hW hRqc hWqs hs.1 hst h.ext
  obtain ⟨k, a₁, a₂, a₃, a₄, -⟩ := exists_common_stage j₁ j₂ j₃ j₄
  exact ⟨k, {
    refl := fun x y hx ↦ by
      simpa only [Category.comp_id] using h₁ x _ (comp_eq_comp_map_left a₁ hx)
    symm := fun x y hx ↦ h₂ x _ (comp_eq_comp_map_left a₂ hx)
    trans := fun x x' y hx ↦ h₃ x x' _ (comp_eq_comp_map_left a₃ hx)
    ext := fun x x' y hx ↦ h₄ x x' _ (comp_eq_comp_map_left a₄ hx) }⟩

end Descent

/-! ### The quotient over a stage -/

section Quotient

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {T T' L : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : T' ⟶ T} {W₀ R₀ W₁ R₁ : BigFppfOver B S hS}
  {s t : R₀ ⟶ W₀} {ω : yoneda.obj W₀ ⟶ T} {β : W₁ ⟶ W₀} {ω₁ : yoneda.obj W₁ ⟶ T'}
  {γ : R₁ ⟶ R₀} {s₁ t₁ : R₁ ⟶ W₁}

/-- The base change of a pair `s, t : R₀ ⟶ W₀` of morphisms over `T` along `p : T' ⟶ T`, in the
site. -/
structure IsPairBaseChange (s t : R₀ ⟶ W₀) (ω : yoneda.obj W₀ ⟶ T) (p : T' ⟶ T) (β : W₁ ⟶ W₀)
    (ω₁ : yoneda.obj W₁ ⟶ T') (γ : R₁ ⟶ R₀) (s₁ t₁ : R₁ ⟶ W₁) : Prop where
  /-- `W₁` is the base change of `W₀`. -/
  isPullback : IsPullback (yoneda.map β) ω₁ ω p
  /-- `R₁` is the base change of `R₀`. -/
  isPullback' : IsPullback (yoneda.map γ) (yoneda.map s₁ ≫ ω₁) (yoneda.map s ≫ ω) p
  /-- `s₁` is the base change of `s`. -/
  comp_left : s₁ ≫ β = γ ≫ s
  /-- `t₁` is the base change of `t`. -/
  comp_right : t₁ ≫ β = γ ≫ t
  /-- `s₁` and `t₁` agree over `T'`. -/
  w : yoneda.map s₁ ≫ ω₁ = yoneda.map t₁ ≫ ω₁

namespace IsPairBaseChange

variable (h : IsPairBaseChange s t ω p β ω₁ γ s₁ t₁)
include h

/-- `R₁` is the fibre product of `s` and `W₁ ⟶ W₀`. -/
theorem isPullback_left : IsPullback γ s₁ s β := by
  refine IsPullback.of_map yoneda h.comp_left.symm (IsPullback.of_bot (h₃₁ := p) h.isPullback' ?_
    h.isPullback.flip.flip)
  rw [← yoneda.map_comp, ← yoneda.map_comp, h.comp_left]

/-- `R₁` is the fibre product of `t` and `W₁ ⟶ W₀`. -/
theorem isPullback_right (hst : yoneda.map s ≫ ω = yoneda.map t ≫ ω) : IsPullback γ t₁ t β := by
  refine IsPullback.of_map yoneda h.comp_right.symm (IsPullback.of_bot (h₃₁ := p) ?_ ?_
    h.isPullback.flip.flip)
  · rw [← h.w, ← hst]
    exact h.isPullback'
  · rw [← yoneda.map_comp, ← yoneda.map_comp, h.comp_right]

/-- A pair of points of `W₁` over `T'` whose images in `W₀` lift to `R₀` lifts to `R₁`. -/
theorem exists_lift {A : BigFppfOver B S hS} (x y : A ⟶ W₁)
    (hxy : yoneda.map x ≫ ω₁ = yoneda.map y ≫ ω₁) {v : yoneda.obj A ⟶ yoneda.obj R₀}
    (hv : v ≫ yoneda.map s = yoneda.map (x ≫ β)) (hv' : v ≫ yoneda.map t = yoneda.map (y ≫ β)) :
    ∃ r : A ⟶ R₁, r ≫ s₁ = x ∧ r ≫ t₁ = y := by
  let r := yoneda.preimage (h.isPullback'.lift v (yoneda.map x ≫ ω₁)
    (by rw [reassoc_of% hv, yoneda.map_comp, Category.assoc, Category.assoc, h.isPullback.w]))
  have hr : yoneda.map r ≫ yoneda.map γ = v := by
    rw [yoneda.map_preimage, h.isPullback'.lift_fst]
  have hr' : yoneda.map r ≫ yoneda.map s₁ ≫ ω₁ = yoneda.map x ≫ ω₁ := by
    rw [yoneda.map_preimage, h.isPullback'.lift_snd]
  refine ⟨r, yoneda.map_injective (h.isPullback.hom_ext ?_ ?_),
    yoneda.map_injective (h.isPullback.hom_ext ?_ ?_)⟩
  · rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, h.comp_left, ← hv, ← hr]
    simp only [yoneda.map_comp, Category.assoc]
  · rw [yoneda.map_comp, Category.assoc, hr']
  · rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, h.comp_right, ← hv', ← hr]
    simp only [yoneda.map_comp, Category.assoc]
  · rw [yoneda.map_comp, Category.assoc, ← h.w, hr', hxy]

/-- If `(s, t)` is jointly monic after base change along `p`, then `(s₁, t₁)` is jointly monic. -/
theorem jointlyMono₂ (hT' : IsAlgebraicSpace B S hS T')
    (he : IsEquivalenceRelationAfter (yoneda.map s) (yoneda.map t) ω p) :
    JointlyMono₂ ((Over.post (X := B.obj hS) B.inclusion).map s₁)
      ((Over.post (X := B.obj hS) B.inclusion).map t₁) := by
  let K := atlasKernelPair B S hS ω₁ hT'.diagonal_representable
  let ρ : R₁ ⟶ K.R := yoneda.preimage (K.kernelPair.lift (yoneda.map s₁) (yoneda.map t₁) h.w)
  have hρ₁ : ρ ≫ K.s = s₁ := yoneda.map_injective (by
    rw [yoneda.map_comp, yoneda.map_preimage, K.kernelPair.lift_fst])
  have hρ₂ : ρ ≫ K.t = t₁ := yoneda.map_injective (by
    rw [yoneda.map_comp, yoneda.map_preimage, K.kernelPair.lift_snd])
  refine jointlyMono₂_of_mono_to_kernelPair B S hS ω₁ K.s K.t K.kernelPair s₁ t₁ ρ hρ₁ hρ₂
    ⟨fun x x' hx ↦ ?_⟩
  have h₁ : x ≫ yoneda.map s₁ = x' ≫ yoneda.map s₁ := by
    rw [← hρ₁, yoneda.map_comp, reassoc_of% hx]
  have h₂ : x ≫ yoneda.map t₁ = x' ≫ yoneda.map t₁ := by
    rw [← hρ₂, yoneda.map_comp, reassoc_of% hx]
  refine h.isPullback'.hom_ext (he.ext _ _ (x ≫ yoneda.map s₁ ≫ ω₁) ?_ ?_ ?_)
    (by rw [reassoc_of% h₁])
  · rw [Category.assoc, h.isPullback'.w]
    simp only [Category.assoc]
  · rw [Category.assoc, Category.assoc, ← yoneda.map_comp, ← h.comp_left, yoneda.map_comp,
      reassoc_of% h₁]
  · rw [Category.assoc, Category.assoc, ← yoneda.map_comp, ← h.comp_right, yoneda.map_comp,
      reassoc_of% h₂]

/-- Let `T'` be quasi-compact and quasi-separated, and `(s, t)` an equivalence relation after base
change along `p`, with étale base change `(s₁, t₁)`, `R₁` quasi-compact and `W₁` affine and of
finite presentation over `T'`. Then `(s₁, t₁)` has a quotient of finite presentation over `T'`. -/
theorem exists_quotient (hT' : IsAlgebraicSpace B S hS T')
    (hT'qc : IsQuasiCompactSpace B S hS T') (hT'qs : IsAbsolutelyQuasiSeparated B S hS T')
    (he : IsEquivalenceRelationAfter (yoneda.map s) (yoneda.map t) ω p)
    (hW₁ : IsAffine ((BigFppfOver.toScheme B S hS).obj W₁)) (hω₁ : IsFinitePresentation B S hS ω₁)
    (hs₁ : Etale ((BigFppfOver.toScheme B S hS).map s₁))
    (ht₁ : Etale ((BigFppfOver.toScheme B S hS).map t₁))
    (hR₁ : IsQuasiCompactSpace B S hS (yoneda.obj R₁)) :
    ∃ (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B S hS X)
      (q : yoneda.obj W₁ ⟶ X) (y : X ⟶ T'), representableSurjective B S hS q ∧
      representableEtale B S hS q ∧ IsPullback (yoneda.map s₁) (yoneda.map t₁) q q ∧ q ≫ y = ω₁ ∧
      IsFinitePresentation B S hS y := by
  have hγ : yoneda.map γ ≫ yoneda.map s ≫ ω = (yoneda.map s₁ ≫ ω₁) ≫ p := h.isPullback'.w
  obtain ⟨v₁, hv₁, hv₁'⟩ := he.refl (yoneda.map β) ω₁ h.isPullback.w
  obtain ⟨refl, hr, hr'⟩ := h.exists_lift (𝟙 _) (𝟙 _) rfl (v := v₁)
    (by rw [hv₁, Category.id_comp]) (by rw [hv₁', Category.id_comp])
  obtain ⟨v₂, hv₂, hv₂'⟩ := he.symm (yoneda.map γ) _ hγ
  obtain ⟨symm, hs, hs'⟩ := h.exists_lift t₁ s₁ h.w.symm (v := v₂)
    (by rw [hv₂, h.comp_right, yoneda.map_comp]) (by rw [hv₂', h.comp_left, yoneda.map_comp])
  obtain ⟨v₃, hv₃, hv₃'⟩ := he.trans (yoneda.map (pullback.fst t₁ s₁ ≫ γ))
    (yoneda.map (pullback.snd t₁ s₁ ≫ γ)) (yoneda.map (pullback.fst t₁ s₁) ≫ yoneda.map s₁ ≫ ω₁)
    (by rw [yoneda.map_comp, Category.assoc, hγ]; simp only [Category.assoc])
    (by rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, Category.assoc, ← h.comp_left,
      ← h.comp_right, pullback.condition_assoc])
  obtain ⟨comp, hc, hc'⟩ := h.exists_lift (pullback.fst t₁ s₁ ≫ s₁) (pullback.snd t₁ s₁ ≫ t₁)
    (by rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, ← h.w, h.w,
      ← yoneda.map_comp_assoc, pullback.condition, yoneda.map_comp_assoc, h.w]) (v := v₃)
    (by rw [hv₃, ← yoneda.map_comp, Category.assoc, Category.assoc, h.comp_left])
    (by rw [hv₃', ← yoneda.map_comp, Category.assoc, Category.assoc, h.comp_right])
  exact exists_finitePresentation_quotient B S hS hT' hT'qc hT'qs hW₁ s₁ t₁ hs₁ ht₁
    (h.jointlyMono₂ hT' he) refl hr hr' symm hs hs' comp hc hc' ω₁ h.w hω₁ hR₁

/-- A base change along `q ≫ p` is a base change along `q` of one along `p`. -/
theorem exists_factor {q : L ⟶ T'} {W K : BigFppfOver B S hS} {a : W ⟶ W₀}
    {ω₂ : yoneda.obj W ⟶ L} {b : K ⟶ R₀} {k₁ k₂ : K ⟶ W}
    (h' : IsPairBaseChange s t ω (q ≫ p) a ω₂ b k₁ k₂) :
    ∃ (a' : W ⟶ W₁) (b' : K ⟶ R₁), IsPairBaseChange s₁ t₁ ω₁ q a' ω₂ b' k₁ k₂ := by
  let a' := yoneda.preimage (h.isPullback.lift (yoneda.map a) (ω₂ ≫ q)
    (by rw [Category.assoc, h'.isPullback.w]))
  have ha : yoneda.map a' = h.isPullback.lift (yoneda.map a) (ω₂ ≫ q)
    (by rw [Category.assoc, h'.isPullback.w]) := yoneda.map_preimage _
  let b' := yoneda.preimage (h.isPullback'.lift (yoneda.map b) ((yoneda.map k₁ ≫ ω₂) ≫ q)
    (by rw [Category.assoc, h'.isPullback'.w]))
  have hb : yoneda.map b' = h.isPullback'.lift (yoneda.map b) ((yoneda.map k₁ ≫ ω₂) ≫ q)
    (by rw [Category.assoc, h'.isPullback'.w]) := yoneda.map_preimage _
  have hb₁ : yoneda.map b' ≫ yoneda.map s₁ ≫ ω₁ = (yoneda.map k₁ ≫ ω₂) ≫ q := by
    rw [hb, h.isPullback'.lift_snd]
  have hbγ : b' ≫ γ = b := yoneda.map_injective (by
    rw [yoneda.map_comp, hb, h.isPullback'.lift_fst])
  have haβ : a' ≫ β = a := yoneda.map_injective (by rw [yoneda.map_comp, ha, h.isPullback.lift_fst])
  have haω : yoneda.map a' ≫ ω₁ = ω₂ ≫ q := by rw [ha, h.isPullback.lift_snd]
  refine ⟨a', b', ha ▸ h'.isPullback.of_right' h.isPullback,
    hb ▸ h'.isPullback'.of_right' h.isPullback', ?_, ?_, h'.w⟩
  · refine yoneda.map_injective (h.isPullback.hom_ext ?_ ?_)
    · rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, Category.assoc, haβ, h.comp_left,
        reassoc_of% hbγ, h'.comp_left]
    · rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, haω, hb₁,
        Category.assoc]
  · refine yoneda.map_injective (h.isPullback.hom_ext ?_ ?_)
    · rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, Category.assoc, haβ, h.comp_right,
        reassoc_of% hbγ, h'.comp_right]
    · rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, haω, ← h.w, hb₁,
        h'.w, Category.assoc]

end IsPairBaseChange

/-- A pair of morphisms between objects of finite presentation over `T` has a base change along an
affine morphism in the site, again between objects of finite presentation. -/
theorem exists_isPairBaseChange (hT : IsAlgebraicSpace B S hS T) (hT' : IsAlgebraicSpace B S hS T')
    (hp : IsAffineHom B S hS p) (hω : IsFinitePresentation B S hS ω)
    (hρ : IsFinitePresentation B S hS (yoneda.map s ≫ ω))
    (hst : yoneda.map s ≫ ω = yoneda.map t ≫ ω) :
    ∃ (W₁ R₁ : BigFppfOver B S hS) (β : W₁ ⟶ W₀) (ω₁ : yoneda.obj W₁ ⟶ T') (γ : R₁ ⟶ R₀)
      (s₁ t₁ : R₁ ⟶ W₁), IsPairBaseChange s t ω p β ω₁ γ s₁ t₁ ∧
      (IsAffine ((BigFppfOver.toScheme B S hS).obj W₀) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj W₁)) ∧
      IsFinitePresentation B S hS ω₁ ∧ IsFinitePresentation B S hS (yoneda.map s₁ ≫ ω₁) := by
  obtain ⟨W₁, β, ω₁, hW₁, hω₁, hWa⟩ := exists_site_isPullback B S hS hT' hT hp hω
  obtain ⟨R₁, γ, ρ₁, hR₁, hρ₁, -⟩ := exists_site_isPullback B S hS hT' hT hp hρ
  let s₁ := yoneda.preimage (hW₁.lift (yoneda.map (γ ≫ s)) ρ₁
    (by rw [yoneda.map_comp, Category.assoc, hR₁.w]))
  let t₁ := yoneda.preimage (hW₁.lift (yoneda.map (γ ≫ t)) ρ₁
    (by rw [yoneda.map_comp, Category.assoc, ← hst, hR₁.w]))
  have hs : yoneda.map s₁ ≫ ω₁ = ρ₁ := by rw [yoneda.map_preimage, hW₁.lift_snd]
  have ht : yoneda.map t₁ ≫ ω₁ = ρ₁ := by rw [yoneda.map_preimage, hW₁.lift_snd]
  refine ⟨W₁, R₁, β, ω₁, γ, s₁, t₁, ⟨hW₁, hs.symm ▸ hR₁, yoneda.map_injective ?_,
    yoneda.map_injective ?_, hs.trans ht.symm⟩, hWa, hω₁, hs.symm ▸ hρ₁⟩
  · rw [yoneda.map_comp, yoneda.map_preimage, hW₁.lift_fst]
  · rw [yoneda.map_comp, yoneda.map_preimage, hW₁.lift_fst]

variable {W K : BigFppfOver B S hS} {k₁ k₂ : K ⟶ W}

attribute [local instance] MorphismProperty.relative_isStableUnderBaseChange in
/-- Let `X` be the quotient of a relation `(s₁, t₁)` over `T'` and `Y` an algebraic space over `L`
whose étale presentation is the base change of `(s₁, t₁)` along `π : L ⟶ T'`. Then `Y` is the base
change of `X`. -/
theorem nonempty_iso_overPullback_of_presentation (π : L ⟶ T') (hL : IsAlgebraicSpace B S hS L)
    (hT' : IsAlgebraicSpace B S hS T') {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {q : yoneda.obj W₁ ⟶ X} {y : X ⟶ T'}
    (hqs : representableSurjective B S hS q) (hqe : representableEtale B S hS q)
    (hq : IsPullback (yoneda.map s₁) (yoneda.map t₁) q q) (Y : Over L)
    (hY : IsAlgebraicSpace B S hS Y.left) {w : yoneda.obj W ⟶ Y.left}
    (hws : representableSurjective B S hS w) (hwe : representableEtale B S hS w)
    (hK : IsPullback (yoneda.map k₁) (yoneda.map k₂) w w) {a : W ⟶ W₁} {b : K ⟶ R₁}
    (ha : IsPullback (yoneda.map a) (w ≫ Y.hom) (q ≫ y) π) (hs : IsPullback b k₁ s₁ a)
    (ht : IsPullback b k₂ t₁ a) : Nonempty (Y ≅ (Over.pullback π).obj (Over.mk y)) := by
  let c : yoneda.obj W ⟶ pullback y π := pullback.lift (yoneda.map a ≫ q) (w ≫ Y.hom)
    (by rw [Category.assoc, ha.w])
  have hcfst : c ≫ pullback.fst y π = yoneda.map a ≫ q := pullback.lift_fst _ _ _
  have hcsnd : c ≫ pullback.snd y π = w ≫ Y.hom := pullback.lift_snd _ _ _
  have hc : IsPullback (yoneda.map a) c q (pullback.fst y π) :=
    IsPullback.of_bot (v₂₂ := y) (by rw [hcsnd]; exact ha) hcfst.symm
      (IsPullback.of_hasPullback y π)
  have hck : IsPullback (yoneda.map k₁) (yoneda.map k₂) c c := by
    have hsq := (hs.map yoneda).w
    have htq := (ht.map yoneda).w
    refine IsPullback.of_right (h₂₂ := pullback.fst y π) ?_ (pullback.hom_ext ?_ ?_) hc
    · rw [hcfst, ← hsq]
      exact (ht.map yoneda).paste_horiz hq
    · simp only [Category.assoc, hcfst]
      rw [← reassoc_of% hsq, ← reassoc_of% htq, hq.w]
    · simp only [Category.assoc, hcsnd, reassoc_of% hK.w]
  obtain ⟨e, he⟩ := exists_iso_of_common_presentation B S hS hK hck hY
    (isAlgebraicSpace_pullback B S hS y π hX hL hT') hws hwe
    (MorphismProperty.of_isPullback hc hqs) (MorphismProperty.of_isPullback hc hqe)
  refine ⟨Over.isoMk e (hom_ext_of_surjective_etale_atlas B S hS hY hL.isSheaf w hws hwe _ _ ?_)⟩
  rw [reassoc_of% he]
  exact hcsnd

/-- Let `(s, t)` be a pair over `T` that is an equivalence relation, with étale base change, after
base change along the affine morphism `p : T' ⟶ T`. An algebraic space over `L` whose étale
presentation is the base change of `(s, t)` along `π ≫ p` is the base change along `π` of one of
finite presentation over `T'`. -/
theorem exists_overPullback_iso_of_isEquivalenceRelationAfter
    (hT : IsAlgebraicSpace B S hS T) (hT' : IsAlgebraicSpace B S hS T')
    (hT'qc : IsQuasiCompactSpace B S hS T') (hT'qs : IsAbsolutelyQuasiSeparated B S hS T')
    (hp : IsAffineHom B S hS p) (π : L ⟶ T') (hL : IsAlgebraicSpace B S hS L)
    (hW₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)) (hω : IsFinitePresentation B S hS ω)
    (hρ : IsFinitePresentation B S hS (yoneda.map s ≫ ω))
    (hst : yoneda.map s ≫ ω = yoneda.map t ≫ ω)
    (he : IsEquivalenceRelationAfter (yoneda.map s) (yoneda.map t) ω p)
    (hsE : ∀ {V P : BigFppfOver B S hS} (x : V ⟶ W₀) (y : yoneda.obj V ⟶ T'),
      yoneda.map x ≫ ω = y ≫ p → ∀ {u : P ⟶ R₀} {v : P ⟶ V}, IsPullback u v s x →
        Etale ((BigFppfOver.toScheme B S hS).map v))
    (htE : ∀ {V P : BigFppfOver B S hS} (x : V ⟶ W₀) (y : yoneda.obj V ⟶ T'),
      yoneda.map x ≫ ω = y ≫ p → ∀ {u : P ⟶ R₀} {v : P ⟶ V}, IsPullback u v t x →
        Etale ((BigFppfOver.toScheme B S hS).map v))
    (Y : Over L) (hY : IsAlgebraicSpace B S hS Y.left) {w : yoneda.obj W ⟶ Y.left}
    (hws : representableSurjective B S hS w) (hwe : representableEtale B S hS w)
    (hK : IsPullback (yoneda.map k₁) (yoneda.map k₂) w w) {a : W ⟶ W₀} {b : K ⟶ R₀}
    (h : IsPairBaseChange s t ω (π ≫ p) a (w ≫ Y.hom) b k₁ k₂) :
    ∃ Y' : Over T', IsAlgebraicSpace B S hS Y'.left ∧ IsFinitePresentation B S hS Y'.hom ∧
      Nonempty (Y ≅ (Over.pullback π).obj Y') := by
  obtain ⟨W₁, R₁, β, ω₁, γ, s₁, t₁, h₁, hW₁, hω₁, hρ₁⟩ :=
    exists_isPairBaseChange hT hT' hp hω hρ hst
  obtain ⟨X, hX, q, y, hqs, hqe, hq, hqy, hy⟩ := h₁.exists_quotient hT' hT'qc hT'qs he
    (hW₁ hW₀) hω₁ (hsE β ω₁ h₁.isPullback.w h₁.isPullback_left)
    (htE β ω₁ h₁.isPullback.w (h₁.isPullback_right hst))
    (isQuasiCompactSpace_of_isFinitePresentation B S hS _ hT' hT'qc hρ₁)
  obtain ⟨a', b', h'⟩ := h₁.exists_factor h
  exact ⟨Over.mk y, hX, hy, nonempty_iso_overPullback_of_presentation π hL hT' hX hqs hqe hq Y hY
    hws hwe hK (hqy ▸ h'.isPullback) h'.isPullback_left (h'.isPullback_right h₁.w)⟩

end Quotient

end AlgebraicGeometry.Space
