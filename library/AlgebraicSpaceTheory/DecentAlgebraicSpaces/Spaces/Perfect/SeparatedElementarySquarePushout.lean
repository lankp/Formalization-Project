/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SeparatedElementarySquarePushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Perfect.SeparatedFromElementarySquare

/-!
# Separatedness across a cartesian elementary distinguished square

Let `(U_w ⊆ W, f : N ⟶ W)` be an elementary distinguished square of algebraic spaces and `f' : U₁
⟶ U ≅ U_w` the base change of `f`, so that `W` is the pushout `U ⊔_{U₁} N` (Stacks 0DVJ).  A
morphism `g : W ⟶ Y` that is separated on `U` and `N` is separated if the graph `U₁ ⟶ U ×_Y N` is
closed and the morphism `U₁ ×_U U₁ ⟶ N ×_Y N` maps closed sets that do not meet the diagonal to
closed sets.

## Main results

* `AlgebraicGeometry.Space.mem_range_diagonal_or_mem_range_pullbackMap`: a point of `N ×_W N` lies
  on the diagonal or comes from `U₁ ×_U U₁`.
* `AlgebraicGeometry.Space.isSeparated_of_isPullback_of_isClosedMap_offDiagonal`: the criterion.

## Implementation notes

The condition on `U₁ ×_U U₁` replaces the hypothesis of
`AlgebraicGeometry.Space.isSeparated_of_elementaryDistinguishedSquare` (Stacks 0F45).  It is what
the proof of `AlgebraicGeometry.Space.hasCompactification_of_isElementaryDistinguishedSquare`
(Stacks 0F4B) provides.

## References

* [Stacks Project, Tag 0DVJ](https://stacks.math.columbia.edu/tag/0DVJ)
* [Stacks Project, Tag 0F45](https://stacks.math.columbia.edu/tag/0F45)
* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Points

variable {W N U U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
  {Uw : Subfunctor W} {fW : N ⟶ W} (hsq : IsElementaryDistinguishedSquare B S hS hW Uw fW)
  {j : U₁ ⟶ N} {f' : U₁ ⟶ U} {e : U ⟶ Uw.toFunctor} [IsIso e] (hpb : IsPullback j f' fW (e ≫ Uw.ι))

include hsq hpb in
/-- Let `(U_w ⊆ W, f : N ⟶ W)` be an elementary distinguished square whose restriction to `U_w` is
`U₁ ⟶ U ≅ U_w`. Then every point of `N ×_W N` lies on the diagonal or comes from `U₁ ×_U U₁`,
since `f` is an isomorphism over the complement of `U_w`. -/
theorem mem_range_diagonal_or_mem_range_pullbackMap (k : points B S hS (pullback fW fW)) :
    k ∈ Set.range (pointsMap B S hS N (pullback.diagonal fW)) ∨
      k ∈ Set.range (pointsMap B S hS (pullback f' f')
        (pullback.map f' f' fW fW j j (e ≫ Uw.ι) hpb.w.symm hpb.w.symm)) := by
  let p := pullback.fst fW fW ≫ fW
  have hφ {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (φ : F ⟶ pullback fW fW) (T : Subfunctor W)
      (hk : pointsMap B S hS _ p k ∈ Set.range (pointsMap B S hS _ T.ι))
      (l : (T.preimage p).toFunctor ⟶ F) (hl : l ≫ φ = (T.preimage p).ι) :
      k ∈ Set.range (pointsMap B S hS F φ) := by
    obtain ⟨t, ht⟩ := hk
    obtain ⟨y, -, rfl⟩ := exists_points_of_isPullback B S hS (Subfunctor.isPullback_preimage p T) t
      k ht
    exact ⟨pointsMap B S hS _ l y, by rw [← pointsMap_comp_apply, hl]⟩
  by_cases hU : pointsMap B S hS _ p k ∈ Set.range (pointsMap B S hS _ Uw.ι)
  · have h₁ : (Uw.preimage p).ι ≫ p = (Uw.fromPreimage p ≫ inv e) ≫ e ≫ Uw.ι := by
      rw [Category.assoc, IsIso.inv_hom_id_assoc, Subfunctor.fromPreimage_ι]
    have h₂ : ((Uw.preimage p).ι ≫ pullback.snd fW fW) ≫ fW =
        (Uw.fromPreimage p ≫ inv e) ≫ e ≫ Uw.ι := by
      rw [← h₁, Category.assoc, ← pullback.condition]
    refine Or.inr (hφ _ Uw hU (pullback.lift (hpb.lift _ _ ((Category.assoc _ _ _).trans h₁))
      (hpb.lift _ _ h₂) (by rw [hpb.lift_snd, hpb.lift_snd])) (pullback.hom_ext ?_ ?_))
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hpb.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hpb.lift_fst]
  · let T := reducedClosedSubspace B S hS W hW _ hsq.isClosedComplement
    refine Or.inl (hφ _ T
      ((range_pointsMap_ι_reducedClosedSubspace B S hS W hW _ hsq.isClosedComplement).superset hU)
      ((T.preimage p).ι ≫ pullback.fst fW fW) (pullback.hom_ext ?_ ?_))
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      ext c y
      exact ((Subfunctor.isIso_fromPreimage_iff fW T).1 hsq.isIsoOverComplement c _ y.2).unique rfl
        (congrArg (fun φ : pullback fW fW ⟶ W ↦ φ.app c y.1) pullback.condition).symm

end Points

section Separated

attribute [local instance] pointTopology

/-- The composition of a morphism that is closed on points with isomorphisms is closed on points. -/
private theorem isClosedMap_pointsMap_iso_comp_comp {F F' G G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : F ⟶ F') [IsIso a] (φ : F' ⟶ G') (b : G' ⟶ G) [IsIso b]
    (hφ : IsClosedMap (pointsMap B S hS F' φ)) :
    IsClosedMap (pointsMap B S hS F (a ≫ φ ≫ b)) := by
  rw [pointsMap_comp, pointsMap_comp]
  exact (isClosedMap_pointsMap_of_isIso B S hS b).comp
    (hφ.comp (isClosedMap_pointsMap_of_isIso B S hS a))

/-- The morphism `U_w ×_W N ⟶ U_w ×_Y N` is closed on points if the graph `U₁ ⟶ U ×_Y N` is. -/
private theorem isClosedMorphism_mapDesc_of_isPullback
    {Y W N U U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uw : Subfunctor W} {fW : N ⟶ W} {j : U₁ ⟶ N} {f' : U₁ ⟶ U} {e : U ⟶ Uw.toFunctor} [IsIso e]
    (hpb : IsPullback j f' fW (e ≫ Uw.ι)) (g : W ⟶ Y) (hcomm : f' ≫ e ≫ Uw.ι ≫ g = j ≫ fW ≫ g)
    (hUV : IsClosedMorphism B S hS (pullback.lift f' j hcomm)) :
    IsClosedMorphism B S hS (pullback.mapDesc Uw.ι fW g) := by
  have hpb' : IsPullback (f' ≫ e) j Uw.ι fW :=
    hpb.flip.of_iso (Iso.refl _) (asIso e) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)
  let π := pullback.map (e ≫ Uw.ι ≫ g) (fW ≫ g) (Uw.ι ≫ g) (fW ≫ g) e (𝟙 N) (𝟙 Y)
    (by simp) (by simp)
  have : IsIso π := by
    refine ⟨⟨pullback.map (Uw.ι ≫ g) (fW ≫ g) (e ≫ Uw.ι ≫ g) (fW ≫ g) (inv e) (𝟙 N) (𝟙 Y)
      (by simp) (by simp), ?_, ?_⟩⟩ <;> apply pullback.hom_ext <;> simp [π]
  have heq : pullback.mapDesc Uw.ι fW g =
      hpb'.isoPullback.inv ≫ pullback.lift f' j hcomm ≫ π := by
    rw [Iso.eq_inv_comp]
    apply pullback.hom_ext
    · simp only [π, pullback.mapDesc, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        IsPullback.isoPullback_hom_fst, Category.comp_id]
    · simp only [π, pullback.mapDesc, Category.assoc, pullback.lift_snd,
        IsPullback.isoPullback_hom_snd, Category.comp_id]
  rw [IsClosedMorphism, heq]
  exact isClosedMap_pointsMap_iso_comp_comp _ _ _ hUV

/-- Let `d` and `ρ` be maps whose images cover `Q`, and `ρ ∘ δ = d ∘ j`.  Then the image under `m`
of a subset `K` of `Q` is the union of the images of `d⁻¹ K` and of the part of `ρ⁻¹ K` outside
the image of `δ`. -/
private theorem image_eq_image_preimage_union_image_diff {N R U Q Z : Type*} (d : N → Q) (ρ : R → Q)
    (δ : U → R) (j : U → N) (h : ρ ∘ δ = d ∘ j) (hc : ∀ k, k ∈ Set.range d ∨ k ∈ Set.range ρ)
    {m : Q → Z} {K : Set Q} :
    m '' K = (m ∘ d) '' (d ⁻¹' K) ∪ (m ∘ ρ) '' (ρ ⁻¹' K ∩ (Set.range δ)ᶜ) := by
  refine subset_antisymm ?_ (Set.union_subset ?_ ?_)
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨n, rfl⟩ | ⟨r, rfl⟩ := hc k
    · exact Or.inl ⟨n, hk, rfl⟩
    · by_cases hr : r ∈ Set.range δ
      · obtain ⟨u, rfl⟩ := hr
        have hu : ρ (δ u) = d (j u) := congrFun h u
        exact Or.inl ⟨j u, Set.mem_preimage.2 (hu ▸ hk), congrArg m hu.symm⟩
      · exact Or.inr ⟨r, ⟨hk, hr⟩, rfl⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact ⟨_, hn, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, hr.1, rfl⟩

/-- The image in `N ×_Y N` of a closed set of points of `N ×_W N` is the union of a closed subset
of the diagonal and of the image of a closed set of points of `U₁ ×_U U₁` that does not meet the
diagonal. -/
private theorem isClosed_image_mapDesc_of_isPullback {Y W N U U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hW : IsAlgebraicSpace B S hS W)
    (hN : IsAlgebraicSpace B S hS N) (hU₁ : IsAlgebraicSpace B S hS U₁)
    (hU : IsAlgebraicSpace B S hS U) {Uw : Subfunctor W} {fW : N ⟶ W}
    (hsq : IsElementaryDistinguishedSquare B S hS hW Uw fW) {j : U₁ ⟶ N} {f' : U₁ ⟶ U}
    {e : U ⟶ Uw.toFunctor} [IsIso e] (hpb : IsPullback j f' fW (e ≫ Uw.ι))
    (hf' : IsEtale B S hS f') (g : W ⟶ Y) (hqN : IsSeparated B S hS (fW ≫ g))
    (hcomm : f' ≫ e ≫ Uw.ι ≫ g = j ≫ fW ≫ g)
    (hO : ∀ K : Set (points B S hS (pullback f' f')), IsClosed K →
      Disjoint K (Set.range (pointsMap B S hS U₁ (pullback.diagonal f'))) →
      IsClosed (pointsMap B S hS _
        (pullback.map f' f' (fW ≫ g) (fW ≫ g) j j (e ≫ Uw.ι ≫ g) hcomm hcomm) '' K))
    {K : Set (points B S hS (pullback fW fW))} (hK : IsClosed K) :
    IsClosed (pointsMap B S hS _ (pullback.mapDesc fW fW g) '' K) := by
  let ρ := pullback.map f' f' fW fW j j (e ≫ Uw.ι) hpb.w.symm hpb.w.symm
  have h₁ : pullback.diagonal fW ≫ pullback.mapDesc fW fW g = pullback.diagonal (fW ≫ g) := by
    apply pullback.hom_ext <;> simp [pullback.mapDesc]
  have h₂ : ρ ≫ pullback.mapDesc fW fW g =
      pullback.map f' f' (fW ≫ g) (fW ≫ g) j j (e ≫ Uw.ι ≫ g) hcomm hcomm := by
    apply pullback.hom_ext <;> simp [ρ, pullback.mapDesc]
  have h₃ : pullback.diagonal f' ≫ ρ = j ≫ pullback.diagonal fW := by
    apply pullback.hom_ext <;> simp [ρ]
  have hopen := isOpen_range_pointsMap_of_isOpenImmersion B S hS (pullback.diagonal f')
    (isOpenImmersion_diagonal_of_isUnramified B S hS hU₁ hU f'
      (isUnramified_of_isEtale B S hS hf'))
  rw [image_eq_image_preimage_union_image_diff (pointsMap B S hS _ (pullback.diagonal fW))
      (pointsMap B S hS _ ρ) (pointsMap B S hS _ (pullback.diagonal f')) (pointsMap B S hS _ j)
      (by rw [← pointsMap_comp, ← pointsMap_comp, h₃])
      (mem_range_diagonal_or_mem_range_pullbackMap hW hsq hpb), ← pointsMap_comp, ← pointsMap_comp,
    h₁, h₂]
  exact (isClosedMorphism_of_isClosedImmersion B S hS hN
    (isAlgebraicSpace_pullback B S hS _ _ hN hN hY) _ hqN _
    (hK.preimage (continuous_pointsMap B S hS (pullback.diagonal fW)))).union
    (hO _ ((hK.preimage (continuous_pointsMap B S hS ρ)).inter hopen.isClosed_compl)
      (Set.disjoint_left.2 fun _ h h' ↦ h.2 h'))

/-- Let `(U_w ⊆ W, f : N ⟶ W)` be an elementary distinguished square of algebraic spaces whose
restriction to `U_w` is an étale morphism `f' : U₁ ⟶ U ≅ U_w`, and let `g : W ⟶ Y` be separated on
`U` and `N`.  Suppose that the graph `U₁ ⟶ U ×_Y N` is closed on points, and that `U₁ ×_U U₁ ⟶ N
×_Y N` maps closed sets of points that do not meet the diagonal to closed sets.  Then `g` is
separated. -/
theorem isSeparated_of_isPullback_of_isClosedMap_offDiagonal
    {Y W N U U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hW : IsAlgebraicSpace B S hS W) (hN : IsAlgebraicSpace B S hS N)
    (hU₁ : IsAlgebraicSpace B S hS U₁) (hU : IsAlgebraicSpace B S hS U)
    {Uw : Subfunctor W} {fW : N ⟶ W} (hsq : IsElementaryDistinguishedSquare B S hS hW Uw fW)
    {j : U₁ ⟶ N} {f' : U₁ ⟶ U} {e : U ⟶ Uw.toFunctor} [IsIso e]
    (hpb : IsPullback j f' fW (e ≫ Uw.ι)) (hf' : IsEtale B S hS f')
    (g : W ⟶ Y) {qU : U ⟶ Y} {qN : N ⟶ Y} (hgU : e ≫ Uw.ι ≫ g = qU) (hgN : fW ≫ g = qN)
    (hqU : IsSeparated B S hS qU) (hqN : IsSeparated B S hS qN) (hcomm : f' ≫ qU = j ≫ qN)
    (hUV : IsClosedMorphism B S hS (pullback.lift f' j hcomm : U₁ ⟶ pullback qU qN))
    (hO : ∀ K : Set (points B S hS (pullback f' f')), IsClosed K →
      Disjoint K (Set.range (pointsMap B S hS U₁ (pullback.diagonal f'))) →
      IsClosed (pointsMap B S hS _ (pullback.map f' f' qN qN j j qU hcomm hcomm) '' K)) :
    IsSeparated B S hS g := by
  subst hgU hgN
  refine isSeparated_of_elementaryDistinguishedSquare B S hS hW hY g Uw fW hsq ?_ hqN ?_ ?_
  · rw [show Uw.ι ≫ g = inv e ≫ (e ≫ Uw.ι ≫ g) by simp]
    exact isSeparated_comp B S hS _ _ (isSeparated_of_isIso B S hS _) hqU
  · exact isClosedMorphism_mapDesc_of_isPullback hpb g hcomm hUV
  · exact fun K hK ↦
      isClosed_image_mapDesc_of_isPullback hY hW hN hU₁ hU hsq hpb hf' g hqN hcomm hO hK

end Separated

end AlgebraicGeometry.Space

end
