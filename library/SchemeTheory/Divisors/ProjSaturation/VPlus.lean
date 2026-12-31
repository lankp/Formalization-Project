/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjSaturation/VPlus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.GradedAlgebra.AssociatedPrimesHomogeneous
public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjClosedImmersion.Quotient
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Locality
public import SchemeTheory.ConstructionsOfSchemes.ProjQuotientChartIdeal.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.MapBaseChange
public import SchemeTheory.Divisors.ProjChartKernel.Localization
public import SchemeTheory.Divisors.ProjSaturation.IdealOfClosedSubscheme
import Preliminaries.Tags.StacksAttribute

/-!
# The homogeneous ideal of `V₊(I)`

Let `𝒮` be a Noetherian graded ring generated in degree one and `I` a homogeneous ideal. The
homogeneous ideal of the closed subscheme `V₊(I) = Proj (𝒮 ⧸ I)` of `Proj 𝒮` is the saturation of
`I`: the elements `x` with `𝒮 N * x ⊆ I` for some `N`.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.chartFraction_mem_ker_app_projMap_quotientMk_iff`: the
  functions on a basic open that vanish on `V₊(I)`.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.mem_idealOfClosedSubscheme_projMap_quotientMk_iff`: the
  homogeneous ideal is the saturation.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.idealOfClosedSubscheme_projMap_quotientMk_eq`: the case
  of a saturated ideal.

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 0BXD](https://stacks.math.columbia.edu/tag/0BXD)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite HomogeneousLocalization
open AlgebraicGeometry
open DCAG.HomogeneousIdeal

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

-- `V₊(I) ⟶ Proj 𝒮` is a closed immersion.
attribute [local instance] AlgebraicGeometry.Proj.isClosedImmersion_map_quotientMk

variable {S σ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮] (I : HomogeneousIdeal 𝒮)
  (hq : HomogeneousIdeal.irrelevant (quotientGrading I) ≤
    (HomogeneousIdeal.irrelevant 𝒮).map (quotientMk I))

/-! ### Functions that vanish on `V₊(I)` -/

/-- A function `b / f ^ n` on the basic open of `f` vanishes on `V₊(I)` if and only if some `f ^ k *
b` lies in `I`. -/
theorem chartFraction_mem_ker_app_projMap_quotientMk_iff {f : S} {d : ℕ} (hf : f ∈ 𝒮 d)
    (hd : 0 < d) (n : ℕ) (b : 𝒮 (n • d)) :
    chartFraction 𝒮 hf n b ∈
        RingHom.ker ((Proj.map (quotientMk I) hq).app (Proj.basicOpen 𝒮 f)).hom ↔
      ∃ k : ℕ, f ^ k * (b : S) ∈ I.toIdeal := by
  have h := DCAG.ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff
    (quotientMk I) hq hf hd (HomogeneousLocalization.Away.mk 𝒮 hf n (b : S) b.2)
  rw [DCAG.AlgebraicGeometry.HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff] at h
  exact h.trans (exists_congr fun _ ↦ by
    rw [RingHom.mem_ker]; exact Ideal.Quotient.eq_zero_iff_mem)

/-! ### The saturation -/

/-- Let `f` have degree one. The function given by the component of degree `m` of `x` vanishes on
`V₊(I)` if and only if a power of `f` maps the component into `I`. -/
private theorem exists_pow_mul_decompose_mem_iff {f : S} (hf : f ∈ 𝒮 1) (x : S) (m : ℕ) :
    chartFraction 𝒮 hf m ⟨DirectSum.decompose 𝒮 x m, by simp⟩ ∈
        RingHom.ker ((Proj.map (quotientMk I) hq).app (Proj.basicOpen 𝒮 f)).hom ↔
      ∃ k : ℕ, f ^ k * (DirectSum.decompose 𝒮 x m : S) ∈ I.toIdeal :=
  chartFraction_mem_ker_app_projMap_quotientMk_iff 𝒮 I hq hf Nat.one_pos m _

/-- A power of an element of degree one maps each element of the homogeneous ideal of `V₊(I)` into
`I`. -/
theorem exists_pow_mul_mem_of_mem_idealOfClosedSubscheme_projMap_quotientMk
    (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) {f : S} (hf : f ∈ 𝒮 1) (x : S)
    (hx : x ∈ idealOfClosedSubscheme 𝒮 (Proj.map (quotientMk I) hq)) :
    ∃ k : ℕ, f ^ k * x ∈ I.toIdeal := by
  classical
  have := isInvertible_twistingSheaf 𝒮 hgen
  have hcomp : ∀ m : ℕ, ∃ k : ℕ,
      f ^ k * ((DirectSum.decompose 𝒮 x m : S)) ∈ I.toIdeal := by
    intro m
    have hmem : (DirectSum.decompose 𝒮 x m : S) ∈
        idealOfClosedSubscheme 𝒮 (Proj.map (quotientMk I) hq) :=
      (Ideal.IsHomogeneous.mem_iff 𝒮
        (idealOfClosedSubscheme_isHomogeneous 𝒮 (Proj.map (quotientMk I) hq))).mp hx m
    exact (exists_pow_mul_decompose_mem_iff 𝒮 I hq hf x m).mp
      (chartFraction_mem_ker_app_of_mem_idealOfClosedSubscheme 𝒮 hf Nat.one_pos
        (Proj.map (quotientMk I) hq) m _ hmem)
  choose k hk using hcomp
  obtain ⟨K, hK⟩ : ∃ K, ∀ m ∈ (DirectSum.decompose 𝒮 x).support, k m ≤ K :=
    ⟨(DirectSum.decompose 𝒮 x).support.sup k, fun m hm ↦ Finset.le_sup hm⟩
  refine ⟨K, ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒮 x, Finset.mul_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  rw [← Nat.sub_add_cancel (hK m hm), pow_add, mul_assoc]
  exact Ideal.mul_mem_left _ _ (hk m)

/-- An element `x` lies in the homogeneous ideal of `V₊(I)` if and only if `𝒮 N * x ⊆ I` for some
`N`. -/
@[stacks 0BXK "standard_saturation"]
theorem mem_idealOfClosedSubscheme_projMap_quotientMk_iff [IsNoetherianRing S]
    (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) (x : S) :
    x ∈ idealOfClosedSubscheme 𝒮 (Proj.map (quotientMk I) hq) ↔
      ∃ N : ℕ, ∀ y : S, y ∈ 𝒮 N → y * x ∈ I.toIdeal := by
  classical
  constructor
  · intro hx
    have hrad : (HomogeneousIdeal.irrelevant 𝒮).toIdeal ≤
        (I.toIdeal.colon (Ideal.span {x})).radical := by
      rw [← span_degreeOne_eq_irrelevant 𝒮 hgen, Ideal.span_le]
      intro g hg
      obtain ⟨k, hk⟩ := exists_pow_mul_mem_of_mem_idealOfClosedSubscheme_projMap_quotientMk
        𝒮 I hq hgen hg x hx
      exact SetLike.mem_coe.mpr (Ideal.mem_radical_iff.mpr
        ⟨k, Ideal.mem_colon_span_singleton.mpr hk⟩)
    obtain ⟨N, hN⟩ :=
      Ideal.exists_pow_le_of_le_radical_of_fg hrad (Ideal.fg_of_isNoetherianRing _)
    exact ⟨N, fun y hy ↦ Ideal.mem_colon_span_singleton.mp
      (hN (mem_irrelevant_pow_of_mem 𝒮 hgen N hy))⟩
  · rintro ⟨N, hN⟩
    rw [← DirectSum.sum_support_decompose 𝒮 x]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    refine mem_idealOfClosedSubscheme_of_forall_chartFraction_mem_ker 𝒮 Nat.one_pos
      (fun g : 𝒮 1 ↦ (g : S)) (fun g ↦ g.2)
      (DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top 𝒮 hgen)
      (Proj.map (quotientMk I) hq) (m := m) ⟨_, by simp⟩ fun g ↦ ?_
    refine (exists_pow_mul_decompose_mem_iff 𝒮 I hq g.2 x m).mpr ⟨N, ?_⟩
    have hgN : (g : S) ^ N ∈ 𝒮 N := by simpa using SetLike.pow_mem_graded (A := 𝒮) N g.2
    have h := (DCAG.GradedRing.mul_mem_isHomogeneous_iff_forall_proj 𝒮 I.2 hgN x).mp
      (hN _ hgN) m
    rwa [GradedRing.proj_apply] at h

/-! ### Saturated ideals -/

/-- A saturated homogeneous ideal `I` is the homogeneous ideal of `V₊(I)`. -/
theorem idealOfClosedSubscheme_projMap_quotientMk_eq [IsNoetherianRing S]
    (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤)
    (hsat : ∀ x : S, (∃ N : ℕ, ∀ y : S, y ∈ 𝒮 N → y * x ∈ I.toIdeal) → x ∈ I.toIdeal) :
    idealOfClosedSubscheme 𝒮 (Proj.map (quotientMk I) hq) = I.toIdeal :=
  Ideal.ext fun x ↦
    (mem_idealOfClosedSubscheme_projMap_quotientMk_iff 𝒮 I hq hgen x).trans
      ⟨hsat x, fun hx ↦ ⟨0, fun _ _ ↦ Ideal.mul_mem_left _ _ hx⟩⟩

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end
