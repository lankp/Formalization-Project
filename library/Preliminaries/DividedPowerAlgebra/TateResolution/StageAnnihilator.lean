/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/StageAnnihilator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.StageDecomposition

/-!
# Elements of a graded divided-power polynomial algebra killed by a scalar

Let `B` be a graded divided-power polynomial algebra over a coefficient algebra `P`, both over a
commutative ring `R'`, and let `f ∈ R'`. If an element of `P` killed by `f` lies in
`ann (f) • P`, then the same holds in `B`: an element of `B` killed by `f` lies in
`ann (f) • B`.

This is the conclusion for which freeness of `B` over `R'` is used in
[Stacks, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS) — through
`DividedPowers.TateResolution.exists_derivation_of_differentialLift` — and it is proved here
without a basis, by induction over the finite-variable stages: a coefficient of an element killed
by `f` is itself killed by `f`, because the coefficients of an element of a successor stage are
unique.

The hypothesis holds for a polynomial algebra, coefficient by coefficient, which is the case the
tag needs.

## Implementation notes

The submodule `ann (f) • ⊤` of `B` is stable under multiplication by an arbitrary element of
`B`, by `smul_mul_assoc` on its generators; that is what lets a coefficient lying in it be
multiplied back by a power of the new variable.

The induction is over `Finset.induction_on`, whose `insert` uses the `DecidableEq` instance
introduced by `classical`, while the successor clause of `GradedDividedPowerPolynomial` uses
`Classical.decEq`. The decomposition lemmas are therefore stated for an index set described by
its membership, and the step passes the membership description rather than an equation between
the two `insert`s.

## References

* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

section

variable {R' : Type u} {P : Type v} {B : Type w}
  [CommRing R'] [Ring P] [Algebra R' P] [Ring B] [Algebra R' B]
  {ℬ : ℕ → Submodule R' B} [GradedAlgebra ℬ] [IsStrictlyGradedComm ℬ]
  {δ : DividedPowerStructure ℬ} {ι' : P →ₐ[R'] B}

/-- Every finite-variable stage is stable under the scalars. -/
public theorem smul_mem_finiteVariableStage
    {J : Type z} (T : J → B) (S : Finset J) (r : R') {b : B}
    (hb : b ∈ finiteVariableStage δ ι' T S) :
    r • b ∈ finiteVariableStage δ ι' T S := by
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (algebraMap_mem_finiteVariableStage δ ι' T S r) hb

end

end DividedPowers.TateResolution

end
