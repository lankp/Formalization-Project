/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/TwistWeights.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.TwistSections

/-!
# The `ℤ^{n+1}`-graded description of a Čech term of the standard cover

The proof of [Stacks, Tag 01XT] computes the cohomology of a twist `𝒪(d)` on projective
`n`-space by splitting the Čech complex of the `n + 1` standard charts according to the
`ℤ^{n+1}`-valued *Laurent weight* of a monomial. This file identifies the Čech term

`Γ(D₊(T_{i₀} ⋯ T_{i_p}), 𝒪(d)) = (R[T₀, …, Tₙ, 1/(T_{i₀} ⋯ T_{i_p})])_d`

with the free `R`-module on the Laurent monomials `Tᵉ` whose exponent vector `e : ℤ^{n+1}`
has total degree `∑ᵢ eᵢ = d` and is nonnegative on every coordinate that was not inverted.

`DCAG.ProjectiveCohomology.sectionsTwistProdXEquiv` identifies the Čech term with the
degree-`d` part `awayGrading` of the localization, the set of single fractions `a / fᵐ` with `a`
homogeneous, and `DCAG.PartialLaurent` gives the localization its Laurent monomial basis and
its `ℤ^{n+1}`-grading by weight. The total-degree-`d` part of the first is spanned by exactly the
weight vectors of total degree `d` of the second.

## Main results

* `DCAG.ProjectiveCohomology.finite_nonneg_weights` and
  `DCAG.ProjectiveCohomology.finite_neg_weights`: the all-nonnegative and the all-negative
  weights of a fixed total degree are **finite** in number.

## Implementation notes

No attribute for [Stacks, Tag 01XT] is attached: that tag is a statement about the cohomology
groups `H^q(ℙⁿ_R, 𝒪(d))`, and nothing here mentions cohomology.

`awayGrading` is a `Submodule ℤ`, the shape `DirectSum.Decomposition` over `ℤ` requires, and so
carries no basis over `R`. Its carrier is stable under `R` (`smul_mem_integerGrading`), and
`awayGradingSubmodule` is the same set as a `Submodule R`.

`TwistWeight` is a subtype of `Fin (n + 1) → ℤ`, matching `DCAG.PartialLaurent.basisProdX`,
while the computations run over `Fin (n + 1) →₀ ℤ`; `DCAG.PartialLaurent.prodXIndexEquiv`
mediates between the two.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 0G6J](https://stacks.math.columbia.edu/tag/0G6J)
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory
open TopologicalSpace Opposite
open DCAG.PartialLaurent

universe u

namespace DCAG.ProjectiveCohomology

/-! ### The two extreme weight ranges are finite -/

section Finiteness

variable {n : ℕ}

/-- The vectors in `ℤ^{n+1}` with every entry in `[lo, hi]` form a finite set. -/
theorem finite_setOf_forall_mem_Icc (lo hi : ℤ) :
    {e : Fin (n + 1) → ℤ | ∀ i, e i ∈ Set.Icc lo hi}.Finite :=
  Set.Finite.subset (Set.Finite.pi fun _ : Fin (n + 1) => Set.finite_Icc lo hi)
    fun _ he i _ => he i

/-- **The nonnegative weights of a fixed total degree form a finite set.** -/
theorem finite_nonneg_weights (d : ℤ) :
    {e : Fin (n + 1) → ℤ | (∑ i, e i) = d ∧ ∀ i, 0 ≤ e i}.Finite := by
  refine Set.Finite.subset (finite_setOf_forall_mem_Icc (n := n) 0 d) ?_
  rintro e ⟨hsum, hnn⟩ i
  refine ⟨hnn i, ?_⟩
  rw [← hsum]
  exact Finset.single_le_sum (f := e) (fun j _ => hnn j) (Finset.mem_univ i)

/-- **The strictly negative weights of a fixed total degree form a finite set.** -/
theorem finite_neg_weights (d : ℤ) :
    {e : Fin (n + 1) → ℤ | (∑ i, e i) = d ∧ ∀ i, e i < 0}.Finite := by
  refine Set.Finite.subset (finite_setOf_forall_mem_Icc (n := n) d (-1)) ?_
  rintro e ⟨hsum, hneg⟩ i
  have hi := hneg i
  refine ⟨?_, by omega⟩
  have hle : -(e i) ≤ ∑ j, -(e j) :=
    Finset.single_le_sum (f := fun j => -(e j)) (fun j _ => neg_nonneg.2 (hneg j).le)
      (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib, hsum] at hle
  omega

/-- The nonnegative weights of a fixed total degree form a finite type. -/
instance finite_subtype_nonneg_weights (d : ℤ) :
    Finite {e : Fin (n + 1) → ℤ // (∑ i, e i) = d ∧ ∀ i, 0 ≤ e i} :=
  (finite_nonneg_weights (n := n) d).to_subtype

/-- The strictly negative weights of a fixed total degree form a finite type. -/
instance finite_subtype_neg_weights (d : ℤ) :
    Finite {e : Fin (n + 1) → ℤ // (∑ i, e i) = d ∧ ∀ i, e i < 0} :=
  (finite_neg_weights (n := n) d).to_subtype

end Finiteness

end DCAG.ProjectiveCohomology

end
