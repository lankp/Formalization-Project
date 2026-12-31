/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularIdealSheaf/KoszulRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulResolutionOfIdealSheaf
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.MoreOnAlgebra.LengthLeGenerators
public import Preliminaries.SheavesOfModules.RegularSequence.KoszulQuotientIdentification
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Divisors.Characterization.ConormalSheaves
public import SchemeTheory.Divisors.ClosedComposition
public import SchemeTheory.Divisors.FlatBaseChange
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
public import SchemeTheory.Divisors.RegularOpenIndependence
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.AffineDiagonal

/-!
# The number of generators of a Koszul-regular ideal sheaf

Let `J` be an ideal sheaf on a ringed space `Y`. At a point of the support of `𝒪_Y ⧸ J`, the least
number of generators of `J` near the point is the length of every Koszul-regular sequence that
generates `J` there.

## Main definitions

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.localGeneratorCount`: the least number of generators
  near a point.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.rankLocus`: the largest open where this number is `n` on
  the support.

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.localGeneratorCount_eq`

## References

* [Stacks Project, Tag 0BQZ](https://stacks.math.columbia.edu/tag/0BQZ)
* [Stacks Project, Tag 063D](https://stacks.math.columbia.edu/tag/063D)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasiRegular DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

variable {Y : RingedSpace.{u}} (J : (structureSheafModule Y).Submodule)

/-- The least number of generators of `J` on a neighborhood of `y`. -/
def localGeneratorCount (y : Y) : ℕ :=
  sInf {m | ∃ (U : Opens Y) (_ : y ∈ U) (f : Fin m → Y.presheaf.obj (op U)),
    IsGeneratedByOn Y J U f}

/-- The largest open on which `localGeneratorCount J` is `n` at the points of the support of `𝒪_Y ⧸
J`. -/
def rankLocus (n : ℤ) : Opens Y :=
  sSup {U : Opens Y | ∀ y ∈ U, y ∈ idealQuotientSupport Y J → (localGeneratorCount J y : ℤ) = n}

variable {J}

/-- The germs at `y` of sections of `J` lie in the ideal of the germs of a sequence that generates
`J` near `y`. -/
theorem jid_germFamily_le {U U' : Opens Y} {r s : ℕ} {f : Fin r → Y.presheaf.obj (op U)}
    (hf : ∀ i, f i ∈ J.obj (op U)) {g : Fin s → Y.presheaf.obj (op U')}
    (hg : IsGeneratedByOn Y J U' g) (y : Y) (hy : y ∈ U) (hy' : y ∈ U') :
    Ideal.span (Set.range (germFamily Y U f y hy)) ≤
      Ideal.span (Set.range (germFamily Y U' g y hy')) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hres : Y.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op (f i) ∈
      (generatedIdealOn Y U' g).obj (op (U ⊓ U')) := by
    rw [← hg (U ⊓ U') inf_le_right]
    exact J.toSubmodule.map_mem _ (hf i)
  have h := (mem_generatedIdealOn_iff U' g (U ⊓ U') inf_le_right _).mp hres y ⟨hy, hy'⟩
  rwa [TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (inf_le_left : U ⊓ U' ≤ U)) y
    ⟨hy, hy'⟩ (f i)] at h

/-- At a point of the support of `𝒪_Y ⧸ J`, the germs of generators of `J` generate a proper ideal.
-/
theorem jid_germFamily_ne_top {U : Opens Y} {r : ℕ} {f : Fin r → Y.presheaf.obj (op U)}
    (hf : IsGeneratedByOn Y J U f) (y : Y) (hy : y ∈ U)
    (hyS : y ∈ idealQuotientSupport Y J) :
    Ideal.span (Set.range (germFamily Y U f y hy)) ≠ ⊤ := by
  classical
  intro htop
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    ((Ideal.eq_top_iff_one _).mp htop)
  obtain ⟨W₀, hyW₀, σ, hσ⟩ := exists_common_germ_presheaf Y.presheaf y c Finset.univ
  set W₁ : Opens Y := W₀ ⊓ U
  have hyW₁ : y ∈ W₁ := ⟨hyW₀, hy⟩
  let a : Y.presheaf.obj (op W₁) :=
    ∑ i, Y.presheaf.map (homOfLE (inf_le_left : W₁ ≤ W₀)).op (σ i) *
      Y.presheaf.map (homOfLE (inf_le_right : W₁ ≤ U)).op (f i) - 1
  have ha : Y.presheaf.germ W₁ y hyW₁ a = 0 := by
    simp only [a, map_sub, map_sum, map_mul, map_one, TopCat.Presheaf.germ_res_apply]
    rw [sub_eq_zero, ← hc]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (· * Y.presheaf.germ U y hy (f i)) (hσ i (Finset.mem_univ i))
  obtain ⟨W, hyW, hWW₁, hW⟩ := exists_nhds_eq_zero_of_germ_eq_zero W₁ a y hyW₁ ha
  refine (notMem_idealQuotientSupport_of_one_mem J y W hyW ?_) hyS
  have hfW : ∀ i, Y.presheaf.map (homOfLE (hWW₁.trans inf_le_right)).op (f i) ∈ J.obj (op W) :=
    fun i ↦ J.toSubmodule.map_mem _ (mem_of_isGeneratedByOn Y J U f hf i)
  have h1 : (1 : Y.presheaf.obj (op W)) =
      ∑ i, Y.presheaf.map (homOfLE hWW₁).op
        (Y.presheaf.map (homOfLE (inf_le_left : W₁ ≤ W₀)).op (σ i)) *
          Y.presheaf.map (homOfLE (hWW₁.trans inf_le_right)).op (f i) := by
    simp only [a, map_sub, map_sum, map_mul, map_one, sub_eq_zero] at hW
    rw [← hW]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (ConcreteCategory.congr_hom
      (Y.presheaf.map_comp (homOfLE inf_le_right).op (homOfLE hWW₁).op) (f i)).symm
  rw [h1]
  exact Submodule.sum_mem _ fun i _ ↦ J.toSubmodule.obj (op W) |>.smul_mem _ (hfW i)

/-- If a sequence of length `n` generates `J` near a point of the support of `𝒪_Y ⧸ J` and its
Koszul complex is exact in positive degrees, then `n` is the least number of generators near the
point. -/
theorem localGeneratorCount_eq {U : Opens Y} {n : ℕ} {f : Fin n → Y.presheaf.obj (op U)}
    (hK : IsKoszulSequenceExactOn Y U f (fun j ↦ 0 < j)) (hf : IsGeneratedByOn Y J U f)
    (y : Y) (hy : y ∈ U) (hyS : y ∈ idealQuotientSupport Y J) :
    localGeneratorCount J y = n := by
  have hmem : n ∈ {m | ∃ (U : Opens Y) (_ : y ∈ U) (f : Fin m → Y.presheaf.obj (op U)),
      IsGeneratedByOn Y J U f} := ⟨U, hy, f, hf⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨U', hy', g, hg⟩ := Nat.sInf_mem ⟨n, hmem⟩
  exact Koszul.length_le_of_span_eq (germFamily Y U f y hy) (germFamily Y U' g y hy')
    ((isKoszulSequenceExactOn_iff_forall_germ_isKoszulRegular Y U f).mp hK y hy)
    (jid_germFamily_ne_top hf y hy hyS)
    (le_antisymm (jid_germFamily_le (mem_of_isGeneratedByOn Y J U f hf) hg y hy hy')
      (jid_germFamily_le (mem_of_isGeneratedByOn Y J U' g hg) hf y hy' hy))

/-- If a sequence of length `n` generates `J` over `U` and its Koszul complex is exact in positive
degrees, then `U` lies in `rankLocus J n`. -/
theorem le_rankLocus {U : Opens Y} {n : ℕ} {f : Fin n → Y.presheaf.obj (op U)}
    (hK : IsKoszulSequenceExactOn Y U f (fun j ↦ 0 < j)) (hf : IsGeneratedByOn Y J U f) :
    U ≤ rankLocus J n :=
  le_sSup fun y hy hyS ↦ by rw [localGeneratorCount_eq hK hf y hy hyS]

/-- At a point of the support in `rankLocus J n`, the least number of generators is `n`. -/
theorem localGeneratorCount_eq_of_mem_rankLocus {n : ℤ} {y : Y} (hy : y ∈ rankLocus J n)
    (hyS : y ∈ idealQuotientSupport Y J) : (localGeneratorCount J y : ℤ) = n := by
  obtain ⟨U, hU, hyU⟩ := Opens.mem_sSup.mp hy
  exact hU y hyU hyS

end DCAG.AlgebraicGeometry.RegularIdealSheaf
