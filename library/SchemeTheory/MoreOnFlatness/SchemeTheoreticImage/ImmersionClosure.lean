/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeTheoreticImage/ImmersionClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# The scheme-theoretic closure of an immersion and of a graph

Let `i : U ⟶ T` be a quasi-compact immersion with scheme-theoretic closure `Z`.  If the
image of `i` is closed in an open `W` of `T` that contains it, then the inverse image of `W` in `Z`
is `U`.  This is applied to the graph of a morphism in the product of two compactifications.

## Main definitions

* `AlgebraicGeometry.GraphClosure.graph`: the graph `U ⟶ Xb ×_V P` of a morphism from an open of
  `Xb` to an open of `P`.
* `AlgebraicGeometry.GraphClosure.closureFst` and `AlgebraicGeometry.GraphClosure.closureSnd`: the
  projections of its scheme-theoretic closure.

## Main results

* `AlgebraicGeometry.Scheme.Hom.range_imageι`: the scheme-theoretic closure of a quasi-compact
  morphism has the closure of the range as underlying set.
* `AlgebraicGeometry.Scheme.Hom.preimage_imageι_eq_opensRange_toImage`: the inverse image of `W` in
  the closure is `U`.
* `AlgebraicGeometry.GraphClosure.preimage_closureFst` and
  `AlgebraicGeometry.GraphClosure.preimage_closureSnd`: the inverse images of the two opens in the
  closure of the graph are `U`.

## References

* [Stacks Project, Tag 0ATT](https://stacks.math.columbia.edu/tag/0ATT)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {U T : Scheme.{u}} (i : U ⟶ T)

/-- The scheme-theoretic closure of a quasi-compact morphism has the closure of the range as
underlying set.  See also [EGA, I 9.5.10], [EGA, I 9.5.4]. -/
theorem range_imageι [QuasiCompact i] :
    Set.range i.imageι = closure (Set.range i) := by
  rw [IdealSheafData.range_subschemeι, Hom.support_ker]

/-- Let `i : U ⟶ T` be a quasi-compact immersion and `W` an open of `T` that contains the range of
`i` and in which this range is closed.  Then the inverse image of `W` in the scheme-theoretic
closure of `i` is `U`.  See also [EGA, I 3.7.2]. -/
theorem preimage_imageι_eq_opensRange_toImage [IsImmersion i] [QuasiCompact i] (W : T.Opens)
    (hW : Set.range i ⊆ W)
    (hcl : IsClosed (((↑) : W → T) ⁻¹' Set.range i)) :
    i.imageι ⁻¹ᵁ W = i.toImage.opensRange := by
  ext z
  simp only [Opens.map_coe, Set.mem_preimage, SetLike.mem_coe, Hom.coe_opensRange,
    Set.mem_range]
  constructor
  · intro hz
    have hcl' : i.imageι z ∈ closure (Set.range i) := by
      rw [← range_imageι]; exact ⟨z, rfl⟩
    have hmem : (⟨i.imageι z, hz⟩ : W) ∈
        closure (((↑) : W → T) ⁻¹' Set.range i) := by
      rw [W.isOpen.isOpenEmbedding_subtypeVal.closure_eq_preimage_closure_image]
      refine closure_mono ?_ hcl'
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨i x, hW ⟨x, rfl⟩⟩, ⟨x, rfl⟩, rfl⟩
    rw [hcl.closure_eq] at hmem
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, i.imageι.isEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, Hom.toImage_imageι]
    exact hx
  · rintro ⟨x, rfl⟩
    rw [← Scheme.Hom.comp_apply, Hom.toImage_imageι]
    exact hW ⟨x, rfl⟩

/-- If a quasi-compact immersion `i : U ⟶ T` factors through a closed immersion into an open `W` of
`T`, then the inverse image of `W` in the scheme-theoretic closure of `i` is `U`.  See also
[EGA, I 3.7.2]. -/
theorem preimage_imageι_eq_opensRange_toImage_of_isClosedImmersion [IsImmersion i]
    [QuasiCompact i] (W : T.Opens) (c : U ⟶ W.toScheme) [IsClosedImmersion c]
    (hc : c ≫ W.ι = i) :
    i.imageι ⁻¹ᵁ W = i.toImage.opensRange := by
  refine preimage_imageι_eq_opensRange_toImage i W ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [← hc, Scheme.Hom.comp_apply]
    exact (c x).2
  · have : ((↑) : W → T) ⁻¹' Set.range i = Set.range c := by
      ext y
      simp only [Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, Subtype.ext ((congrArg (fun k : _ ⟶ T ↦ k x) hc).trans hx)⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, (congrArg (fun k : _ ⟶ T ↦ k x) hc).symm⟩
    rw [this]
    exact c.isClosedEmbedding.isClosed_range

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.GraphClosure

open Limits

variable {V Xb P U A : Scheme.{u}} (π₁ : Xb ⟶ V) (π₂ : P ⟶ V) (u : U ⟶ Xb) (a : A ⟶ P)
  (i : U ⟶ A) (h : u ≫ π₁ = i ≫ a ≫ π₂)

/-- The graph `U ⟶ Xb ×_V P` of the morphism `U ⟶ A ⟶ P`, for a morphism `u : U ⟶ Xb`. -/
noncomputable abbrev graph : U ⟶ pullback π₁ π₂ := pullback.lift u (i ≫ a) h

/-- The graph followed by the first projection is `u`. -/
@[reassoc (attr := simp)]
theorem graph_fst : graph π₁ π₂ u a i h ≫ pullback.fst π₁ π₂ = u := pullback.lift_fst _ _ _

/-- The graph followed by the second projection is `i ≫ a`. -/
@[reassoc (attr := simp)]
theorem graph_snd : graph π₁ π₂ u a i h ≫ pullback.snd π₁ π₂ = i ≫ a := pullback.lift_snd _ _ _

/-- The graph as a morphism to the inverse image of `U` under the first projection. -/
noncomputable def graphToFst [IsOpenImmersion u] :
    U ⟶ (pullback.fst π₁ π₂ ⁻¹ᵁ u.opensRange).toScheme :=
  IsOpenImmersion.lift (pullback.fst π₁ π₂ ⁻¹ᵁ u.opensRange).ι (graph π₁ π₂ u a i h) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (graph π₁ π₂ u a i h ≫ pullback.fst π₁ π₂) x ∈ u.opensRange
    rw [graph_fst]
    exact ⟨x, rfl⟩)

/-- The morphism `graphToFst` followed by the inclusion is the graph. -/
@[reassoc (attr := simp)]
theorem graphToFst_ι [IsOpenImmersion u] :
    graphToFst π₁ π₂ u a i h ≫ (pullback.fst π₁ π₂ ⁻¹ᵁ u.opensRange).ι = graph π₁ π₂ u a i h :=
  IsOpenImmersion.lift_fac _ _ _

/-- The graph as a morphism to the inverse image of `A` under the second projection. -/
noncomputable def graphToSnd [IsOpenImmersion a] :
    U ⟶ (pullback.snd π₁ π₂ ⁻¹ᵁ a.opensRange).toScheme :=
  IsOpenImmersion.lift (pullback.snd π₁ π₂ ⁻¹ᵁ a.opensRange).ι (graph π₁ π₂ u a i h) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (graph π₁ π₂ u a i h ≫ pullback.snd π₁ π₂) x ∈ a.opensRange
    rw [graph_snd, Scheme.Hom.comp_apply]
    exact ⟨i x, rfl⟩)

/-- The morphism `graphToSnd` followed by the inclusion is the graph. -/
@[reassoc (attr := simp)]
theorem graphToSnd_ι [IsOpenImmersion a] :
    graphToSnd π₁ π₂ u a i h ≫ (pullback.snd π₁ π₂ ⁻¹ᵁ a.opensRange).ι = graph π₁ π₂ u a i h :=
  IsOpenImmersion.lift_fac _ _ _

/-- Let `f ≫ s = k ≫ o` with `k` a closed immersion, `o` an open immersion and `s` separated with
range in that of `o`.  Then `f` is a closed immersion. -/
private theorem isClosedImmersion_of_comp_eq_of_isSeparated {X Y B C : Scheme.{u}} (f : X ⟶ Y)
    (k : X ⟶ B) (o : B ⟶ C) (s : Y ⟶ C) [IsOpenImmersion o] [IsSeparated s] [IsClosedImmersion k]
    (hs : Set.range s ⊆ Set.range o) (w : f ≫ s = k ≫ o) : IsClosedImmersion f := by
  let q : Y ⟶ B := IsOpenImmersion.lift o s hs
  have hqo : q ≫ o = s := IsOpenImmersion.lift_fac _ _ _
  have hq : f ≫ q = k := by rw [← cancel_mono o, Category.assoc, hqo, w]
  have : IsSeparated (q ≫ o) := by rw [hqo]; infer_instance
  have : IsSeparated q := IsSeparated.of_comp q o
  have : IsClosedImmersion (f ≫ q) := by rw [hq]; infer_instance
  exact IsClosedImmersion.of_comp f q

/-- The graph is a closed immersion into the inverse image of `U`.  See also [EGA, I 5.4.3]. -/
theorem isClosedImmersion_graphToFst [IsOpenImmersion u] [IsSeparated π₂] :
    IsClosedImmersion (graphToFst π₁ π₂ u a i h) :=
  isClosedImmersion_of_comp_eq_of_isSeparated _ (𝟙 U) u
    ((pullback.fst π₁ π₂ ⁻¹ᵁ u.opensRange).ι ≫ pullback.fst π₁ π₂)
    (by rintro _ ⟨w, rfl⟩; exact w.2)
    (by rw [graphToFst_ι_assoc, graph_fst, Category.id_comp])

/-- If `U ⟶ A` is a closed immersion, then the graph is a closed immersion into the inverse image of
`A`.  See also [EGA, I 5.4.3]. -/
theorem isClosedImmersion_graphToSnd [IsOpenImmersion a] [IsSeparated π₁]
    [IsClosedImmersion i] : IsClosedImmersion (graphToSnd π₁ π₂ u a i h) :=
  isClosedImmersion_of_comp_eq_of_isSeparated _ i a
    ((pullback.snd π₁ π₂ ⁻¹ᵁ a.opensRange).ι ≫ pullback.snd π₁ π₂)
    (by rintro _ ⟨w, rfl⟩; exact w.2)
    (by rw [graphToSnd_ι_assoc, graph_snd])

/-- The graph is an immersion. -/
instance isImmersion_graph [IsOpenImmersion u] [IsSeparated π₂] :
    IsImmersion (graph π₁ π₂ u a i h) := by
  have := isClosedImmersion_graphToFst π₁ π₂ u a i h
  rw [← graphToFst_ι π₁ π₂ u a i h]
  infer_instance

/-- The first projection of the scheme-theoretic closure of the graph. -/
noncomputable abbrev closureFst : (graph π₁ π₂ u a i h).image ⟶ Xb :=
  (graph π₁ π₂ u a i h).imageι ≫ pullback.fst π₁ π₂

/-- The second projection of the scheme-theoretic closure of the graph.  See also
[SGA, 7 XVIII 3.1]. -/
noncomputable abbrev closureSnd : (graph π₁ π₂ u a i h).image ⟶ P :=
  (graph π₁ π₂ u a i h).imageι ≫ pullback.snd π₁ π₂

/-- On `U`, the first projection of the closure of the graph is `u`. -/
@[reassoc (attr := simp)]
theorem toImage_closureFst : (graph π₁ π₂ u a i h).toImage ≫ closureFst π₁ π₂ u a i h = u :=
  (Scheme.Hom.toImage_imageι_assoc ..).trans (graph_fst ..)

/-- On `U`, the second projection of the closure of the graph is `i ≫ a`. -/
@[reassoc (attr := simp)]
theorem toImage_closureSnd :
    (graph π₁ π₂ u a i h).toImage ≫ closureSnd π₁ π₂ u a i h = i ≫ a :=
  (Scheme.Hom.toImage_imageι_assoc ..).trans (graph_snd ..)

/-- The inverse image of `U` under the first projection of the closure of the graph is `U`. -/
theorem preimage_closureFst [IsOpenImmersion u] [IsSeparated π₂]
    [QuasiCompact (graph π₁ π₂ u a i h)] :
    closureFst π₁ π₂ u a i h ⁻¹ᵁ u.opensRange = (graph π₁ π₂ u a i h).toImage.opensRange := by
  have := isClosedImmersion_graphToFst π₁ π₂ u a i h
  rw [closureFst, Scheme.Hom.comp_preimage]
  exact Scheme.Hom.preimage_imageι_eq_opensRange_toImage_of_isClosedImmersion _ _
    (graphToFst π₁ π₂ u a i h) (graphToFst_ι π₁ π₂ u a i h)

/-- The inverse image of `A` under the second projection of the closure of the graph is `U`, if
`U ⟶ A` is a closed immersion. -/
theorem preimage_closureSnd [IsOpenImmersion u] [IsOpenImmersion a] [IsSeparated π₁]
    [IsSeparated π₂] [IsClosedImmersion i] [QuasiCompact (graph π₁ π₂ u a i h)] :
    closureSnd π₁ π₂ u a i h ⁻¹ᵁ a.opensRange = (graph π₁ π₂ u a i h).toImage.opensRange := by
  have := isClosedImmersion_graphToSnd π₁ π₂ u a i h
  rw [closureSnd, Scheme.Hom.comp_preimage]
  exact Scheme.Hom.preimage_imageι_eq_opensRange_toImage_of_isClosedImmersion _ _
    (graphToSnd π₁ π₂ u a i h) (graphToSnd_ι π₁ π₂ u a i h)

/-- A commutative square `t ≫ g = ι ≫ a` with open immersions `t : U ⟶ Z` and `a : A ⟶ P` is
cartesian if the inverse image of `A` under `g` is `U`. -/
theorem _root_.AlgebraicGeometry.isPullback_of_preimage_opensRange_eq {U Z A P : Scheme.{u}}
    (t : U ⟶ Z) (ι : U ⟶ A) (g : Z ⟶ P) (a : A ⟶ P) [IsOpenImmersion t] [IsOpenImmersion a]
    (w : t ≫ g = ι ≫ a) (hpre : g ⁻¹ᵁ a.opensRange = t.opensRange) :
    IsPullback t ι g a := by
  have H : ∀ s : PullbackCone g a, Set.range s.fst ⊆ Set.range t := by
    intro s z hz
    obtain ⟨x, rfl⟩ := hz
    have : g (s.fst x) ∈ a.opensRange := by
      rw [← Scheme.Hom.comp_apply, s.condition, Scheme.Hom.comp_apply]
      exact ⟨s.snd x, rfl⟩
    have h' : s.fst x ∈ g ⁻¹ᵁ a.opensRange := this
    rw [hpre] at h'
    exact h'
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => IsOpenImmersion.lift t s.fst (H s))
    (fun s => IsOpenImmersion.lift_fac _ _ _) (fun s => ?_) (fun s m h₁ _ => ?_)⟩⟩
  · have hl := IsOpenImmersion.lift_fac t s.fst (H s)
    apply (cancel_mono a).1
    calc IsOpenImmersion.lift t s.fst (H s) ≫ ι ≫ a
        = IsOpenImmersion.lift t s.fst (H s) ≫ t ≫ g := by rw [w]
      _ = s.fst ≫ g := by rw [← Category.assoc, hl]
      _ = s.snd ≫ a := s.condition
  · have hl := IsOpenImmersion.lift_fac t s.fst (H s)
    rw [← cancel_mono t, hl]
    exact h₁

/-- Let `u' : U ⟶ Z` and `u : U ⟶ X` be open immersions and `g : Z ⟶ X` with `u' ≫ g = u`.  If the
inverse image of `U` under `g` is `U`, then `g` is an isomorphism over `U`. -/
theorem _root_.AlgebraicGeometry.isPullback_id_of_preimage_opensRange_eq {U Z X : Scheme.{u}}
    (u' : U ⟶ Z) (g : Z ⟶ X) (u : U ⟶ X) [IsOpenImmersion u'] [IsOpenImmersion u]
    (w : u' ≫ g = u) (hpre : g ⁻¹ᵁ u.opensRange = u'.opensRange) :
    IsPullback u' (𝟙 U) g u :=
  isPullback_of_preimage_opensRange_eq u' (𝟙 U) g u (by rw [w, Category.id_comp]) hpre

end AlgebraicGeometry.GraphClosure
