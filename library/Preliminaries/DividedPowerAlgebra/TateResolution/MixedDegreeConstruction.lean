/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/MixedDegreeConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroCore
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence

/-!
# Graded divided power polynomial algebras with given variables

## Main results

* `DividedPowers.TateResolution.exists_gradedDividedPowerPolynomial`: for a commutative algebra
  $P$ and sets $J_n$ there is a graded divided power polynomial algebra over $P$ with the
  variables $J_n$ in degree $n + 1$.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

/-- For a commutative algebra $P$ and sets $J_n$ there is a graded divided power polynomial algebra
over $P$ with the variables $J_n$ in degree $n + 1$. -/
@[stacks 09PN "graded divided power polynomial algebra over a prescribed degree-zero algebra"]
theorem exists_gradedDividedPowerPolynomial {R : Type u} [CommRing R] (P : Type v)
    [CommRing P] [Algebra R P] (indices : ℕ → Type (max u v w)) :
    ∃ (A : Type (max u v w)) (ringA : Ring A),
      letI : Ring A := ringA
      ∃ algebraA : Algebra R A,
        letI : Algebra R A := algebraA
        ∃ (Aᵢ : ℕ → Submodule R A) (gradedA : GradedAlgebra Aᵢ),
          letI : GradedAlgebra Aᵢ := gradedA
          ∃ strictA : IsStrictlyGradedComm Aᵢ,
            letI : IsStrictlyGradedComm Aᵢ := strictA
            ∃ (γ : DividedPowerStructure Aᵢ) (ι : P →ₐ[R] A)
              (h : GradedDividedPowerPolynomial Aᵢ γ ι), h.indices = indices := by
  let : DecidableEq (Σ n : ℕ, indices n) := Classical.decEq _
  obtain ⟨C, ringC, algebraC, Cᵢ, gradedC, strictC, δ, ι, T, hinj, hgrade, -, hTmem,
      hsupport, hsucc, -⟩ :=
    exists_setVariableDividedPowerExtension.{u, v, max u v w, 0} (degreeZeroGrade R P)
      (degreeZeroDividedPowers R P) (Σ n : ℕ, indices n) (fun j ↦ j.1 + 1)
      (fun j ↦ Nat.succ_pos j.1)
  let : Ring C := ringC
  let : Algebra R C := algebraC
  let : GradedAlgebra Cᵢ := gradedC
  let : IsStrictlyGradedComm Cᵢ := strictC
  exact ⟨C, ringC, algebraC, Cᵢ, gradedC, strictC, δ, ι,
    { indices := indices
      generator := T
      generator_mem := hTmem
      coefficient_mem := fun p ↦ hgrade 0 p (mem_degreeZeroGrade_zero R P p)
      coefficient_injective := hinj
      finite_support := hsupport
      successor := hsucc }, rfl⟩

end DividedPowers.TateResolution
