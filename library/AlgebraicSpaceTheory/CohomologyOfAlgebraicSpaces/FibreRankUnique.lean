/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/FibreRankUnique.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Mathlib.Tactic.Basify

/-!
# The degree of the fibres of a chart off the locus of largest degree

## Main results

* `AlgebraicGeometry.Space.lt_of_presheaf_isFiniteLocallyFreeOfRank_of_range_subset`: over the
  locus where the degree of the fibres of a chart is less than `d`, a base change of the chart that
  is finite locally free of rank `r` has `r < d`.

## References

* [Stacks Project, Tag 07S8](https://stacks.math.columbia.edu/tag/07S8)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A base change to schemes of a relatively finite locally free morphism of rank `r` is finite
locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_of_presheaf
    {Pp T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {pr₂ : Pp ⟶ T} {r : ℕ}
    (h : (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
      (BigFppfOver.toScheme B S hS)).presheaf pr₂)
    {a b : BigFppfOver B S hS} (γ : yoneda.obj a ⟶ T) (fst : yoneda.obj b ⟶ Pp) (snd : b ⟶ a)
    (hsq : IsPullback fst (yoneda.map snd) pr₂ γ) :
    IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map snd) r :=
  h.2 γ fst snd hsq

/-- If `Z 0` is empty, then a point of `Z d` lies in `Z (s + 1)` and not in `Z s`, for some `s < d`.
-/
theorem exists_lt_mem_diff {α : Type*} {Z : ℕ → Set α} (h0 : Z 0 = ∅) {x : α} :
    ∀ {d : ℕ}, x ∈ Z d → ∃ s < d, x ∈ Z (s + 1) \ Z s
  | 0, hx => absurd hx (by simp [h0])
  | d + 1, hx => by
    by_cases h : x ∈ Z d
    · obtain ⟨s, hs, hxs⟩ := exists_lt_mem_diff h0 h
      exact ⟨s, hs.trans d.lt_succ_self, hxs⟩
    · exact ⟨d, d.lt_succ_self, hx, h⟩

/-- Let `Z 0 = ∅`, `Z 1`, …, `Z (d + 1)` be subsets of `|X|` such that `Z (r + 1) ∖ Z r` is the
locus over which `g : W ⟶ X` is finite locally free of rank `r`, for `r ≤ d`. If `T ⟶ X` maps the
nonempty `|T|` into `Z d` and `g` becomes finite locally free of rank `r` over `T`, then `r < d`. -/
theorem lt_of_presheaf_isFiniteLocallyFreeOfRank_of_range_subset
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (W : BigFppfOver B S hS) (g : yoneda.obj W ⟶ X)
    (d : ℕ) (Z : ℕ → Set (points B S hS X)) (hZ0 : Z 0 = ∅)
    (hZchar : ∀ r : ℕ, r ≤ d → ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X),
      IsAlgebraicSpace B S hS T →
      ∀ (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T),
        IsPullback pr₁ pr₂ g hm →
        ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
            (BigFppfOver.toScheme B S hS)).presheaf pr₂ ↔
          Set.range (pointsMap B S hS T hm) ⊆ Z (r + 1) \ Z r))
    (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X)
    (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T)
    (hsq : IsPullback pr₁ pr₂ g hm) (t : points B S hS T)
    (hTsub : Set.range (pointsMap B S hS T hm) ⊆ Z d) (r : ℕ)
    (hflf : (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
      (BigFppfOver.toScheme B S hS)).presheaf pr₂) :
    r < d := by
  obtain ⟨p, -⟩ := Quot.exists_rep t
  set γ : yoneda.obj (FieldValuedPoint.siteObject B S hS T p) ⟶ T := yonedaEquiv.symm p.value
    with hγ
  have hrange : Set.range (pointsMap B S hS
      (yoneda.obj (FieldValuedPoint.siteObject B S hS T p)) (γ ≫ hm)) =
        {pointsMap B S hS T hm (p.class B S hS T)} := by
    rw [pointsMap_comp, Set.range_comp, hγ, range_pointsMap_yonedaEquiv_symm,
      Set.image_singleton]
  obtain ⟨s, hslt, hs⟩ := exists_lt_mem_diff hZ0 (hTsub ⟨p.class B S hS T, rfl⟩)
  obtain ⟨b, snd, fst, hsq2⟩ := hflf.1 γ
  have hpaste : IsPullback (fst ≫ pr₁) (yoneda.map snd) g (γ ≫ hm) :=
    hsq2.paste_horiz hsq
  have hsrank : (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} s)
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map snd) :=
    (hZchar s hslt.le _ (γ ≫ hm)
      (isAlgebraicSpace_yoneda B S hS (FieldValuedPoint.siteObject B S hS T p)) _
      (fst ≫ pr₁) (yoneda.map snd) hpaste).2 (by
        rw [hrange]
        exact Set.singleton_subset_iff.2 hs)
  have hsq3 : IsPullback (𝟙 (yoneda.obj b)) (yoneda.map snd) (yoneda.map snd)
      (𝟙 (yoneda.obj (FieldValuedPoint.siteObject B S hS T p))) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hrk : IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map snd) r :=
    isFiniteLocallyFreeOfRank_of_presheaf B S hS hflf γ fst snd hsq2
  have hsk : IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map snd) s :=
    isFiniteLocallyFreeOfRank_of_presheaf B S hS hsrank (𝟙 _) (𝟙 _) snd hsq3
  exact (IsFiniteLocallyFreeOfRank.rank_eq_of_point _
    (Classical.arbitrary (Spec (CommRingCat.of p.carrier))) hrk hsk).trans_lt hslt

end AlgebraicGeometry.Space

end
