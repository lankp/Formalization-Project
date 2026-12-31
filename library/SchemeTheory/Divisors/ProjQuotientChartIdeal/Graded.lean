/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjQuotientChartIdeal/Graded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenCover
public import SchemeTheory.ConstructionsOfSchemes.ProjClosedImmersion.Quotient
public import SchemeTheory.ConstructionsOfSchemes.ProjQuotientChartIdeal.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.MapBaseChange
public import SchemeTheory.Divisors.ProjChartKernel.Localization

/-!
# A closed subscheme of `Proj` is the `Proj` of a quotient

Let `𝒮` be a graded ring with `Proj 𝒮` quasi-compact and `i : Z ⟶ Proj 𝒮` a closed immersion with
homogeneous ideal `I`. Then `Z` and `Proj (𝒮 ⧸ I)` have the same ideal sheaf. On the basic open of
`f`, a fraction `a / f ^ n` vanishes on `Z` if and only if some `f ^ k * a` lies in `I`.

## Main results

* `DCAG.ProjChartKerQuotient.exists_equalDegree_finite_cover`: finitely many basic opens of one
  degree cover `Proj 𝒮`.
* `DCAG.ProjChartKerQuotient.app_awayMk_eq_zero_iff`
* `DCAG.ProjChartKerQuotient.ker_eq_ker_projMap_quotientMk`

## References

* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite HomogeneousLocalization
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.HomogeneousIdeal

namespace DCAG.ProjChartKerQuotient

universe u

variable {S σ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ)
  [GradedRing 𝒮]

/-! ### Finite covers -/

/-- A quasi-compact `Proj 𝒮` is covered by the basic opens of finitely many homogeneous elements of
one positive degree. -/
theorem exists_equalDegree_finite_cover [CompactSpace (AlgebraicGeometry.Proj 𝒮)] :
    ∃ (D : ℕ) (t : Finset S), 0 < D ∧ (∀ g ∈ t, g ∈ 𝒮 D) ∧
      ⨆ j : {x : S // x ∈ t}, Proj.basicOpen 𝒮 (j : S) = ⊤ := by
  obtain ⟨D, hD, t, ht, hcov⟩ :=
    _root_.AlgebraicGeometry.Proj.exists_common_degree_finite_basicOpen_cover 𝒮 ⊤
      (by rw [TopologicalSpace.Opens.coe_top]; exact isCompact_univ)
  refine ⟨D, t, hD, ht, ?_⟩
  have hrw : ⨆ j : {x : S // x ∈ t}, Proj.basicOpen 𝒮 (j : S)
      = ⨆ g ∈ t, Proj.basicOpen 𝒮 g ⊓ (⊤ : (AlgebraicGeometry.Proj 𝒮).Opens) := by
    simp only [inf_top_eq]
    rw [iSup_subtype']
  rw [hrw, ← hcov]

/-! ### Functions on a basic open -/

/-- Let finitely many basic opens of elements of degree `d` cover `Proj 𝒮`, and let `f` have degree
`d`. A fraction `a / f ^ n` vanishes on `Z` if and only if some `f ^ k * a` lies in the homogeneous
ideal of `Z`. -/
theorem app_awayMk_eq_zero_iff {d : ℕ} (hd : 0 < d) {ι : Type*} [Finite ι] (fam : ι → S)
    (hfam : ∀ j, fam j ∈ 𝒮 d) (hcov : ⨆ j, Proj.basicOpen 𝒮 (fam j) = ⊤)
    {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] {f : S} (hf : f ∈ 𝒮 d)
    (n : ℕ) (a : S) (ha : a ∈ 𝒮 (n • d)) :
    (i.app (Proj.basicOpen 𝒮 f)).hom
        ((Proj.awayToSection 𝒮 f).hom (HomogeneousLocalization.Away.mk 𝒮 hf n a ha)) = 0 ↔
      ∃ k : ℕ, f ^ k * a ∈
        DCAG.AlgebraicGeometry.IdealOfClosedSubscheme.idealOfClosedSubscheme 𝒮 i := by
  refine ⟨fun h ↦ exists_pow_mul_mem_idealOfClosedSubscheme 𝒮 hd fam hfam hcov hf i n
    ⟨a, ha⟩ (RingHom.mem_ker.mpr h), ?_⟩
  rintro ⟨k, hk⟩
  have hmem : f ^ k * a ∈ 𝒮 ((k + n) • d) := by
    have hp := SetLike.mul_mem_graded (SetLike.pow_mem_graded (A := 𝒮) k hf) ha
    rwa [← add_smul] at hp
  have := isInvertible_twistingSheaf_of_cover 𝒮 fam d hfam hcov (k + n)
  have h1 := chartFraction_mem_ker_app_of_mem_idealOfClosedSubscheme 𝒮 hf hd i
    (k + n) ⟨f ^ k * a, hmem⟩ hk
  rw [chartFraction_pow_mul_left 𝒮 hf k n ⟨a, ha⟩ ⟨f ^ k * a, hmem⟩ rfl] at h1
  exact RingHom.mem_ker.mp h1

/-! ### The ideal sheaves -/

/-- The kernel of the quotient by a homogeneous ideal is the ideal. -/
theorem mem_ker_quotientMk_iff (I : HomogeneousIdeal 𝒮) (a : S) :
    a ∈ RingHom.ker ((quotientMk I : 𝒮 →+*ᵍ quotientGrading I) : S →+* S ⧸ I.toIdeal) ↔
      a ∈ I.toIdeal := by
  rw [RingHom.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- If `Proj 𝒮` is quasi-compact and `I` is the homogeneous ideal of `Z`, then `Z` and `Proj (𝒮 ⧸
I)` have the same ideal sheaf. -/
theorem ker_eq_ker_projMap_quotientMk [CompactSpace (AlgebraicGeometry.Proj 𝒮)]
    {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] (I : HomogeneousIdeal 𝒮)
    (hI : I.toIdeal =
      DCAG.AlgebraicGeometry.IdealOfClosedSubscheme.idealOfClosedSubscheme 𝒮 i)
    (hq : HomogeneousIdeal.irrelevant (quotientGrading I) ≤
      (HomogeneousIdeal.irrelevant 𝒮).map (quotientMk I)) :
    i.ker = (Proj.map (quotientMk I) hq).ker := by
  have : IsClosedImmersion (Proj.map (quotientMk I) hq) :=
    AlgebraicGeometry.Proj.isClosedImmersion_map_quotientMk I
  obtain ⟨D, t, hD, ht, hcov⟩ := exists_equalDegree_finite_cover 𝒮
  have hfam : ∀ j : {x : S // x ∈ t}, (j : S) ∈ 𝒮 D := fun j ↦ ht _ j.2
  have key : ∀ (k : {x : S // x ∈ t}) (z : Away 𝒮 (k : S)),
      (i.app (Proj.basicOpen 𝒮 (k : S))).hom ((Proj.awayToSection 𝒮 (k : S)).hom z) = 0 ↔
        ((Proj.map (quotientMk I) hq).app (Proj.basicOpen 𝒮 (k : S))).hom
          ((Proj.awayToSection 𝒮 (k : S)).hom z) = 0 := by
    intro k z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒮 (hfam k) z
    rw [app_awayMk_eq_zero_iff 𝒮 hD (fun j : {x : S // x ∈ t} ↦ (j : S)) hfam hcov i
      (hfam k) n a ha, ← RingHom.mem_ker,
      DCAG.ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff
        (quotientMk I) hq (hfam k) hD,
      DCAG.AlgebraicGeometry.HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff]
    exact exists_congr fun j ↦
      by rw [mem_ker_quotientMk_iff 𝒮 I, hI]
  refine le_antisymm ?_ ?_ <;>
    refine DCAG.ProjQuotientChartIdeal.ker_le_ker_of_app_awayMk 𝒮 _ _
      (fun j : {x : S // x ∈ t} ↦ (j : S)) (fun _ ↦ D) hfam (fun _ ↦ hD) hcov fun k z ↦ ?_
  exacts [(key k z).1, (key k z).2]

end DCAG.ProjChartKerQuotient

end
