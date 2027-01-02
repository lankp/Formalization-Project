/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/WeakGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSumsLocallySmall

/-!
# The right adjoint of the derived direct image from a generating family

Let `f : X ⟶ Y` be a morphism of schemes. By Brown representability,
`exists_isTriangulated_rightAdjoint_of_generating_of_factorsThroughSigma` in
`CategoryTheory.Pretriangulated` ([Stacks, Tag 0GYH]), the functor
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` has a right adjoint if `D_QCoh(𝒪_X)` has a family of objects that
detects zero objects and through whose sums every morphism from a member to a countable direct sum
factors. A generating family of compact objects is such a family ([Stacks, Tag 0A9E]).

## Main results

* `DCAG.Duality.DerivedPushforward.isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward_of_generating`:
  the right adjoint exists for a quasi-compact quasi-separated morphism with quasi-compact target.

## References

* [Stacks, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks, Tag 0GYH](https://stacks.math.columbia.edu/tag/0GYH)
* [Stacks, Tag 0GYG](https://stacks.math.columbia.edu/tag/0GYG)
* [Stacks, Tag 0GZ0](https://stacks.math.columbia.edu/tag/0GZ0)
* [Stacks, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
* [Stacks, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
* [Stacks, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality.DerivedPushforward

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Let `f : X ⟶ Y` be a quasi-compact quasi-separated morphism of schemes with `Y` quasi-compact.
Suppose that `D_QCoh(𝒪_X)` has a family of objects `E_i` such that every nonzero object receives a
nonzero morphism from some `E_i`, and such that every morphism from some `E_i` to a countable direct
sum `∐ K_n` factors through a direct sum of morphisms `E_{j(n)} ⟶ K_n`. Then
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` has a right adjoint. -/
theorem isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward_of_generating
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y]
    {ι : Type u} (E : ι → DCAG.Duality.quasiCoherentDerivedCategory X)
    (hE : ∀ K : DCAG.Duality.quasiCoherentDerivedCategory X, ¬ IsZero K →
      ∃ (i : ι) (g : E i ⟶ K), g ≠ 0)
    (hE' : ∀ (K : ℕ → DCAG.Duality.quasiCoherentDerivedCategory X) (i : ι) (α : E i ⟶ ∐ K),
      ∃ (j : ℕ → ι) (β : ∀ n, E (j n) ⟶ K n) (γ : E i ⟶ ∐ fun n ↦ E (j n)),
        α = γ ≫ Limits.Sigma.map β) :
    (DCAG.Duality.quasiCoherentDerivedPushforward f
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).IsLeftAdjoint := by
  have hsum := hasCoproducts_quasiCoherentDerivedCategory X
  have (α : Type u) :=
    LocallySmall.preservesColimitsOfShape_discrete_quasiCoherentDerivedPushforward f
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f) α
  obtain ⟨_, adj, _, _⟩ :=
    Pretriangulated.exists_isTriangulated_rightAdjoint_of_generating_of_factorsThroughSigma
      (DCAG.Duality.quasiCoherentDerivedPushforward f _) E hE hE'
  exact adj.isLeftAdjoint

end DCAG.Duality.DerivedPushforward
