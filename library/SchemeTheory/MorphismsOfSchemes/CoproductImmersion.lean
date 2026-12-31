/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CoproductImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension

/-!
# Immersions from a coproduct of two schemes

Let `a : X ⟶ T` and `b : Y ⟶ T` be morphisms of schemes with disjoint images. If both are open
immersions, or both closed immersions, so is `X ⨿ Y ⟶ T`.

## Main results

* `AlgebraicGeometry.isClosedImmersion_coprodDesc`: the case of closed immersions.
* `AlgebraicGeometry.isOpenImmersion_coprodDesc`: the case of open immersions.
* `AlgebraicGeometry.quasiCompact_coprodDesc`: the morphism from the coproduct is quasi-compact if
  both morphisms are.

## Implementation notes

There is no such statement for immersions: the origin and its complement in the affine line are
immersed with disjoint images, and the morphism from their coproduct is not an immersion. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {T X Y : Scheme.{u}} (a : X ⟶ T) (b : Y ⟶ T)

/-- If `a : X ⟶ T` and `b : Y ⟶ T` are closed immersions with disjoint images, `X ⨿ Y ⟶ T` is a
closed immersion. -/
theorem isClosedImmersion_coprodDesc [IsClosedImmersion a] [IsClosedImmersion b]
    (hd : Disjoint (Set.range a.base) (Set.range b.base)) :
    IsClosedImmersion (coprod.desc a b) := by
  have hl : ∀ x : X, (coprod.desc a b).base ((coprod.inl : X ⟶ X ⨿ Y).base x) = a.base x :=
    fun x => congrArg (fun k : X ⟶ T => k.base x) (coprod.inl_desc a b)
  have hr : ∀ x : Y, (coprod.desc a b).base ((coprod.inr : Y ⟶ X ⨿ Y).base x) = b.base x :=
    fun x => congrArg (fun k : Y ⟶ T => k.base x) (coprod.inr_desc a b)
  have hsos : SurjectiveOnStalks (coprod.desc a b) := by
    refine IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{u, 0} X Y) ?_
    rintro (_ | _)
    · change SurjectiveOnStalks ((coprod.inl : X ⟶ X ⨿ Y) ≫ coprod.desc a b)
      rw [coprod.inl_desc]; infer_instance
    · change SurjectiveOnStalks ((coprod.inr : Y ⟶ X ⨿ Y) ≫ coprod.desc a b)
      rw [coprod.inr_desc]; infer_instance
  have hinj : Function.Injective (coprod.desc a b).base := by
    intro p q hpq
    obtain ⟨p', rfl⟩ := (coprodMk X Y).surjective p
    obtain ⟨q', rfl⟩ := (coprodMk X Y).surjective q
    obtain (p' | p') := p' <;> obtain (q' | q') := q' <;>
      simp only [coprodMk_inl, coprodMk_inr] at hpq ⊢
    · exact congrArg _ ((Scheme.Hom.isClosedEmbedding a).injective
        ((hl p').symm.trans (hpq.trans (hl q'))))
    · exact absurd ((hl p').symm.trans (hpq.trans (hr q')))
        (Set.disjoint_iff_forall_ne.mp hd ⟨p', rfl⟩ ⟨q', rfl⟩)
    · exact absurd ((hl q').symm.trans (hpq.symm.trans (hr p')))
        (Set.disjoint_iff_forall_ne.mp hd ⟨q', rfl⟩ ⟨p', rfl⟩)
    · exact congrArg _ ((Scheme.Hom.isClosedEmbedding b).injective
        ((hr p').symm.trans (hpq.trans (hr q'))))
  exact (IsClosedImmersion.iff_isFinite_and_mono (coprod.desc a b)).2
    ⟨inferInstance, hsos.mono_of_injective hinj⟩

/-- If `a : X ⟶ T` and `b : Y ⟶ T` are open immersions with disjoint images, `X ⨿ Y ⟶ T` is an open
immersion. -/
theorem isOpenImmersion_coprodDesc [IsOpenImmersion a] [IsOpenImmersion b]
    (hd : Disjoint (Set.range a.base) (Set.range b.base)) :
    IsOpenImmersion (coprod.desc a b) := by
  have hfam : ∀ i, IsOpenImmersion (coprodDescFamily a b i) := by
    rintro ⟨i⟩; cases i <;> assumption
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion (coprodIsoSigma X Y).inv,
    coprodIsoSigma_inv_comp_coprodDesc]
  refine isOpenImmersion_sigmaDesc
    (fun i : ULift.{u} WalkingPair => (WalkingPair.casesOn i.down X Y : Scheme.{u}))
    (coprodDescFamily a b) ?_
  rintro ⟨i⟩ ⟨j⟩ hij
  cases i <;> cases j
  · exact absurd rfl hij
  · exact hd
  · exact hd.symm
  · exact absurd rfl hij

/-- If `a : X ⟶ T` and `b : Y ⟶ T` are quasi-compact, so is `X ⨿ Y ⟶ T`. -/
theorem quasiCompact_coprodDesc [QuasiCompact a] [QuasiCompact b] :
    QuasiCompact (coprod.desc a b) := by
  have hl : ∀ x : X, (coprod.desc a b).base ((coprod.inl : X ⟶ X ⨿ Y).base x) = a.base x :=
    fun x => congrArg (fun k : X ⟶ T => k.base x) (coprod.inl_desc a b)
  have hr : ∀ x : Y, (coprod.desc a b).base ((coprod.inr : Y ⟶ X ⨿ Y).base x) = b.base x :=
    fun x => congrArg (fun k : Y ⟶ T => k.base x) (coprod.inr_desc a b)
  refine ⟨fun U hUo hUc => ?_⟩
  have hset : (coprod.desc a b).base ⁻¹' U =
      (coprod.inl : X ⟶ X ⨿ Y).base '' (a.base ⁻¹' U) ∪
        (coprod.inr : Y ⟶ X ⨿ Y).base '' (b.base ⁻¹' U) := by
    refine Set.eq_of_subset_of_subset (fun p hp => ?_) (Set.union_subset ?_ ?_)
    · obtain ⟨p', rfl⟩ := (coprodMk X Y).surjective p
      obtain (p' | p') := p'
      · rw [coprodMk_inl] at hp ⊢
        exact Or.inl ⟨p', by rwa [Set.mem_preimage, ← hl p'], rfl⟩
      · rw [coprodMk_inr] at hp ⊢
        exact Or.inr ⟨p', by rwa [Set.mem_preimage, ← hr p'], rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, hl x]
      exact hx
    · rintro _ ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, hr x]
      exact hx
  rw [hset]
  exact (((‹QuasiCompact a›).isCompact_preimage U hUo hUc).image
      (coprod.inl : X ⟶ X ⨿ Y).base.hom.continuous_toFun).union
    (((‹QuasiCompact b›).isCompact_preimage U hUo hUc).image
      (coprod.inr : Y ⟶ X ⨿ Y).base.hom.continuous_toFun)

end AlgebraicGeometry

end
