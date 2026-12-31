/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/UniversallyBoundedFibresComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibres
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedComposition
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Composition of morphisms with universally bounded fibres

Let `V ⟶ U` be a morphism of schemes over `S` and `U ⟶ X` a morphism to an algebraic space. If the
fibres of `V ⟶ U` and of `U ⟶ X` are universally bounded, then so are the fibres of `V ⟶ X`.

## Main results

* `AlgebraicGeometry.Space.hasUniversallyBoundedFibers_comp`: the fibres of `V ⟶ X` are universally
  bounded
* `AlgebraicGeometry.Space.boundsFiberDegrees_toScheme_map_of_hasUniversallyBoundedFibers` and
  `AlgebraicGeometry.Space.hasUniversallyBoundedFibers_yoneda_map_of_boundsFiberDegrees`: for a
  morphism of schemes the notions of universally bounded fibres for schemes and for presheaves agree
* `AlgebraicGeometry.exists_rank_le_of_boundsFiberDegrees_of_iso`: a morphism to the spectrum of a
  field whose fibres have bounded degree is finite locally free

## Implementation notes

The target `X` can be any presheaf on the big fppf site of `S`.

## References

* [Stacks Project, Tag 03J4](https://stacks.math.columbia.edu/tag/03J4)
* [Stacks Project, Tag 03J5](https://stacks.math.columbia.edu/tag/03J5)
* [Stacks Project, Tag 03J6](https://stacks.math.columbia.edu/tag/03J6)
* [Stacks Project, Tag 03JL](https://stacks.math.columbia.edu/tag/03JL)
* [Stacks Project, Tag 03JM](https://stacks.math.columbia.edu/tag/03JM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms

universe u

namespace AlgebraicGeometry

/-- A morphism to the spectrum of a field, with an integer `n` that bounds the degrees of its
fibres, is finite locally free of a rank at most `n`. -/
theorem exists_rank_le_of_boundsFiberDegrees_of_iso {k : Type u} [Field k] {Z W : Scheme.{u}}
    (g : Z ⟶ W)
    (e : W ≅ Spec (.of k)) {n : ℤ} (h : BoundsFiberDegrees g n) :
    ∃ r : ℕ, (r : ℤ) ≤ n ∧ IsFiniteLocallyFreeOfRank g r := by
  have h' : BoundsFiberDegrees (g ≫ e.hom) n := boundsFiberDegrees_of_isPullback
    (show IsPullback (𝟙 Z) (g ≫ e.hom) g e.inv from IsPullback.of_horiz_isIso ⟨by simp⟩) h
  obtain ⟨r, hr, hrank⟩ := (boundsFiberDegrees_iff_field_baseChange (g ≫ e.hom) n).mp h' k (𝟙 _)
  have h₁ : IsFiniteLocallyFreeOfRank.property r (pullback.snd (𝟙 _) (g ≫ e.hom) ≫ g ≫ e.hom) := by
    rw [← pullback.condition, Category.comp_id]
    exact hrank
  exact ⟨r, hr, ((IsFiniteLocallyFreeOfRank.property r).cancel_right_of_respectsIso g e.hom).mp
    (((IsFiniteLocallyFreeOfRank.property r).cancel_left_of_respectsIso _ _).mp h₁)⟩

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If the fibres of a morphism `h_V ⟶ h_U` between schemes over `S` are universally bounded, then
an integer bounds the degrees of the fibres of the morphism of schemes `V ⟶ U`. -/
theorem boundsFiberDegrees_toScheme_map_of_hasUniversallyBoundedFibers
    {V U : BigFppfOver B S hS} (f : V ⟶ U)
    (hf : HasUniversallyBoundedFibers B S hS V (yoneda.map f)) :
    ∃ N : ℕ, BoundsFiberDegrees ((BigFppfOver.toScheme B S hS).map f) (N : ℤ) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n.toNat, fun y ↦ ?_⟩
  have hy : B.Contains (Spec (.of (U.left.1.residueField y))) :=
    Scheme.size_lt_of_mono_quasiCompact (U.left.1.fromSpecResidueField y) U.left.property
  obtain ⟨W, q, i, r, hr, hrank, hpb⟩ := hn (U.left.1.residueField y)
    (residueFieldObject B S hS U y hy) (Iso.refl _) (yoneda.map (residueFieldMap B S hS U y hy))
  obtain ⟨i, rfl⟩ := yoneda.map_surjective i
  have hsq := (IsPullback.of_map_of_faithful yoneda hpb).map (BigFppfOver.toScheme B S hS)
  have hfib := MorphismProperty.RespectsIso.precomp (IsFiniteLocallyFreeOfRank.property r)
    hsq.isoPullback.inv ((BigFppfOver.toScheme B S hS).map q) hrank
  rw [hsq.isoPullback_inv_snd] at hfib
  exact ⟨r, hr.trans (Int.self_le_toNat n), hfib⟩

/-- If an integer bounds the degrees of the fibres of a morphism of schemes `V ⟶ U` over `S`, then
the fibres of the morphism `h_V ⟶ h_U` are universally bounded. -/
theorem hasUniversallyBoundedFibers_yoneda_map_of_boundsFiberDegrees
    {V U : BigFppfOver B S hS} (f : V ⟶ U) (n : ℤ)
    (h : BoundsFiberDegrees ((BigFppfOver.toScheme B S hS).map f) n) :
    HasUniversallyBoundedFibers B S hS V (yoneda.map f) := by
  refine ⟨n, fun k _ T hT ξ ↦ ?_⟩
  obtain ⟨t, rfl⟩ := yoneda.map_surjective ξ
  have hsq := IsPullback.of_hasPullback f t
  obtain ⟨r, hr, hrank⟩ := exists_rank_le_of_boundsFiberDegrees_of_iso _ hT
    (boundsFiberDegrees_of_isPullback (hsq.map (BigFppfOver.toScheme B S hS)) h)
  exact ⟨pullback f t, pullback.snd f t, yoneda.map (pullback.fst f t), r, hr, hrank,
    hsq.map yoneda⟩

/-- Let `f : V ⟶ U` be a morphism of schemes over `S` and `g : U ⟶ X` a morphism over `S`. If the
fibres of `f` and of `g` are universally bounded, then so are the fibres of `V ⟶ X`. -/
@[stacks 03JM]
theorem hasUniversallyBoundedFibers_comp
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V U : BigFppfOver B S hS}
    (f : V ⟶ U) (g : yoneda.obj U ⟶ X)
    (hf : HasUniversallyBoundedFibers B S hS V (yoneda.map f))
    (hg : HasUniversallyBoundedFibers B S hS U g) :
    HasUniversallyBoundedFibers B S hS V (yoneda.map f ≫ g) := by
  obtain ⟨N, hN⟩ :=
    boundsFiberDegrees_toScheme_map_of_hasUniversallyBoundedFibers B S hS f hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨(N : ℤ) * max m 0, fun k _ A hA ξ ↦ ?_⟩
  obtain ⟨P, pA, i, r₀, hr₀, hrank₀, hP⟩ := hm k A hA ξ
  obtain ⟨pU, rfl⟩ := yoneda.map_surjective i
  have hsq := IsPullback.of_hasPullback f pU
  have hcomp : BoundsFiberDegrees ((BigFppfOver.toScheme B S hS).map (pullback.snd f pU ≫ pA))
      ((N : ℤ) * r₀) := by
    rw [Functor.map_comp]
    exact boundsFiberDegrees_comp _ _ _ _ (Int.natCast_nonneg N)
      (boundsFiberDegrees_of_isPullback (hsq.map (BigFppfOver.toScheme B S hS)) hN)
      (boundsFiberDegrees_of_isFiniteLocallyFreeOfRank _ r₀)
  obtain ⟨r, hr, hrank⟩ := exists_rank_le_of_boundsFiberDegrees_of_iso _ hA hcomp
  refine ⟨pullback f pU, pullback.snd f pU ≫ pA, yoneda.map (pullback.fst f pU), r,
    hr.trans (mul_le_mul_of_nonneg_left (hr₀.trans (le_max_left m 0)) (Int.natCast_nonneg N)),
    hrank, ?_⟩
  rw [Functor.map_comp]
  exact (hsq.map yoneda).paste_vert hP

end Space

end AlgebraicGeometry

end
