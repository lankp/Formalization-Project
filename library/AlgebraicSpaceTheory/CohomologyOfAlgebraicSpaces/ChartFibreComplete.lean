/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/ChartFibreComplete.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibres
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldSections
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Lifts of a field-valued point to a chart

## Main results

* `AlgebraicGeometry.Space.exists_eq_of_isFiniteLocallyFreeOfRank_fibre`: if the fibre of a chart
  over a field-valued point has degree `r`, then `r` distinct lifts of the point are all its lifts.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The lifts of `ξ` to the chart `W` embed into the sections of its fibre over `Spec K`. -/
private theorem exists_injective_lifts_to_sections
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X)
    {K : Type u} [Field K] (T : BigFppfOver B S hS)
    (eT : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K))
    (ξ : yoneda.obj T ⟶ X) (V : BigFppfOver B S hS) (p : V ⟶ T)
    (i : yoneda.obj V ⟶ yoneda.obj W) (hsq : IsPullback i (yoneda.map p) c ξ) :
    ∃ f : {m : T ⟶ W // yoneda.map m ≫ c = ξ} →
        {σ : Spec (CommRingCat.of K) ⟶ (BigFppfOver.toScheme B S hS).obj V //
          σ ≫ (BigFppfOver.toScheme B S hS).map p ≫ eT.hom = 𝟙 _},
      Function.Injective f := by
  -- a morphism `T ⟶ W` over `ξ` is a section of the fibre `V ⟶ T`
  have hsec : ∀ m : T ⟶ W, yoneda.map m ≫ c = ξ →
      ∃ s : T ⟶ V, s ≫ p = 𝟙 T ∧ yoneda.map s ≫ i = yoneda.map m := by
    intro m hm
    refine ⟨yoneda.preimage (hsq.lift (yoneda.map m) (𝟙 _) (by rw [hm, Category.id_comp])), ?_,
      ?_⟩
    · refine yoneda.map_injective ?_
      rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, hsq.lift_snd]
      exact (CategoryTheory.Functor.map_id yoneda T).symm
    · rw [yoneda.map_preimage, hsq.lift_fst]
  choose s hs₁ hs₂ using hsec
  refine ⟨fun m ↦ ⟨eT.inv ≫ (BigFppfOver.toScheme B S hS).map (s m.1 m.2), ?_⟩, ?_⟩
  · rw [Category.assoc, ← Category.assoc ((BigFppfOver.toScheme B S hS).map (s m.1 m.2)),
      ← CategoryTheory.Functor.map_comp, hs₁, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id]
  · intro m m' h
    have h2 : s m.1 m.2 = s m'.1 m'.2 :=
      (BigFppfOver.toScheme B S hS).map_injective ((cancel_epi eT.inv).1 (congrArg Subtype.val h))
    refine Subtype.ext (yoneda.map_injective ?_)
    rw [← hs₂ m.1 m.2, ← hs₂ m'.1 m'.2, h2]

/-- Let `c : W ⟶ X` be a chart and `ξ : Spec K ⟶ X` a point over which the fibre of `c` is finite
locally free of rank `r`. If `w` is a family of `n ≥ r` distinct lifts of `ξ` to `W`, then every
lift of `ξ` belongs to it. -/
theorem exists_eq_of_isFiniteLocallyFreeOfRank_fibre
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X)
    {K : Type u} [Field K] (T : BigFppfOver B S hS)
    (eT : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K))
    (ξ : yoneda.obj T ⟶ X) (V : BigFppfOver B S hS) (p : V ⟶ T)
    (i : yoneda.obj V ⟶ yoneda.obj W) (r n : ℕ)
    (hr : DCAG.Morphisms.IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map p) r)
    (hsq : IsPullback i (yoneda.map p) c ξ) (hrn : r ≤ n)
    (w : Fin n → (T ⟶ W)) (hw : ∀ k, yoneda.map (w k) ≫ c = ξ) (hwinj : Function.Injective w)
    (v : T ⟶ W) (hv : yoneda.map v ≫ c = ξ) :
    ∃ k, v = w k := by
  obtain ⟨f, hf⟩ := exists_injective_lifts_to_sections B S hS W c T eT ξ V p i hsq
  have hg : Function.Injective fun k ↦ f ⟨w k, hw k⟩ :=
    hf.comp fun a b h ↦ hwinj (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := DCAG.Morphisms.exists_eq_of_isFiniteLocallyFreeOfRank _ r n
    (DCAG.Morphisms.isFiniteLocallyFreeOfRank_postcomp eT _ hr) hrn
    (fun k ↦ (f ⟨w k, hw k⟩).1) (fun k ↦ (f _).2) (fun a b hab ↦ hg (Subtype.ext hab)) _
    (f ⟨v, hv⟩).2
  exact ⟨k, congrArg Subtype.val (hf (Subtype.ext hk))⟩

end AlgebraicGeometry.Space

end
