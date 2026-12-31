/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/FiniteComplexEulerCharacteristic.lean
StacksFrontier/Homology/Perfect/FibreEulerCharacteristic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Preliminaries.MoreOnAlgebra.Perfect.AdaptedBasis
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Euler characteristic of a bounded complex of finite-dimensional vector spaces

For a cochain complex `C` of `k`-vector spaces, indexed by `ℤ`, whose terms are all
finite-dimensional and all but finitely many of which vanish, the alternating sum of the
dimensions of the cohomology groups agrees with the alternating sum of the dimensions of the
terms.

## Main results

* `DCAG.Perfect.homologyEulerChar_eq_eulerChar`: for such a complex,
  `∑ (-1)^i dim H^i(C) = ∑ (-1)^i dim C^i`.

## References

* [Stacks Project, Tag 0BDJ](https://stacks.math.columbia.edu/tag/0BDJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Perfect

universe u v

/-- Shifting the index of a signed sum by one changes its sign. -/
private theorem finsum_negOnePow_mul_sub_one (r : ℤ → ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * r (i - 1) = -∑ᶠ i : ℤ, (i.negOnePow : ℤ) * r i :=
  calc
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * r (i - 1) =
        ∑ᶠ i : ℤ, ((i + 1).negOnePow : ℤ) * r (i + 1 - 1) :=
      (finsum_comp_equiv (Equiv.addRight (1 : ℤ))).symm
    _ = -∑ᶠ i : ℤ, (i.negOnePow : ℤ) * r i := by
      rw [← finsum_neg_distrib]
      exact finsum_congr fun i ↦ by simp [Int.negOnePow_succ]

private theorem homologyEulerChar_eq_eulerChar_aux {k : Type u} [Field k]
    {C : CochainComplex (ModuleCat.{v} k) ℤ} [hfin : ∀ i : ℤ, Module.Finite k (C.X i)] {i : ℤ} :
    let r (i : ℤ) : ℤ := Module.finrank k (C.d i (i + 1)).hom.range
    ↑i.negOnePow * ↑(Module.finrank k ↑(C.X i)) =
      ↑i.negOnePow * ↑(Module.finrank k ↑(HomologicalComplex.homology C i)) +
          ↑i.negOnePow * r (i - 1) +
        ↑i.negOnePow * r i := by
  intro r
  have := hfin i
  have hi : r (i - 1) = Module.finrank k (C.d (i - 1) i).hom.range := by
    simp only [r]
    rw [sub_add_cancel]
  rw [hi, ← finrank_homology_add_finrank_range C (i - 1) i (i + 1) (by lia) rfl]
  push_cast
  ring

/-- The Euler characteristic of a bounded complex of finite-dimensional vector spaces is that of its
cohomology: `∑ (-1)^i dim H^i(C) = ∑ (-1)^i dim C^i`. -/
@[ega "0 11.10.2" "special case",
  ega "III 7.9.2" "Case where A is a field",
  ega "III 7.9.6" "special case"]
theorem homologyEulerChar_eq_eulerChar {k : Type u} [Field k]
    (C : CochainComplex (ModuleCat.{v} k) ℤ)
    (hfin : ∀ i : ℤ, Module.Finite k (C.X i))
    (hsupp : {i : ℤ | ¬ IsZero (C.X i)}.Finite) :
    HomologicalComplex.homologyEulerChar C = HomologicalComplex.eulerChar C := by
  let r (i : ℤ) : ℤ := Module.finrank k (C.d i (i + 1)).hom.range
  have hz (i : ℤ) (hi : i ∉ {i : ℤ | ¬ IsZero (C.X i)}) : IsZero (C.X i) := not_not.1 hi
  have hr : (fun i ↦ (i.negOnePow : ℤ) * r i).HasFiniteSupport :=
    hsupp.subset <| Function.support_subset_iff'.2 fun i hi ↦ by
      have : r i = 0 := by simp [r, (hz i hi).eq_of_src (C.d i (i + 1)) 0]
      simp [this]
  have hr' : (fun i ↦ (i.negOnePow : ℤ) * r (i - 1)).HasFiniteSupport :=
    (hsupp.image (· + 1)).subset <| Function.support_subset_iff'.2 fun i hi ↦ by
      have : r (i - 1) = 0 := by
        have h := hz (i - 1) fun h ↦ hi ⟨i - 1, h, by simp⟩
        simp [r, h.eq_of_src (C.d (i - 1) (i - 1 + 1)) 0]
      simp [this]
  have hh : (fun i ↦ (i.negOnePow : ℤ) * Module.finrank k (C.homology i)).HasFiniteSupport :=
    hsupp.subset <| Function.support_subset_iff'.2 fun i hi ↦ by
      have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.ExactAt.of_isZero (hz i hi)).isZero_homology
      simp [Module.finrank_zero_of_subsingleton]
  have h (i : ℤ) : (i.negOnePow : ℤ) * Module.finrank k (C.X i) =
      (i.negOnePow : ℤ) * Module.finrank k (C.homology i) + (i.negOnePow : ℤ) * r (i - 1) +
        (i.negOnePow : ℤ) * r i := homologyEulerChar_eq_eulerChar_aux
  have hsum : ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank k (C.X i) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank k (C.homology i) := by
    rw [finsum_congr h, finsum_add_distrib ((hh.union hr').subset (Function.support_add _ _)) hr,
      finsum_add_distrib hh hr', finsum_negOnePow_mul_sub_one, neg_add_cancel_right]
  simpa [HomologicalComplex.homologyEulerChar, HomologicalComplex.eulerChar,
    GradedObject.eulerChar, ComplexShape.χ, ComplexShape.eulerCharSignsUpInt] using hsum.symm

end DCAG.Perfect
