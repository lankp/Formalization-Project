/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/FiniteTateTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.NoetherianCycles
public import Preliminaries.DividedPowerAlgebra.TateResolution.StagePresentation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TateColimitDifferential
public import Preliminaries.Tags.StacksAttribute

/-! # Tate's degreewise finite tower

`library/Preliminaries/DividedPowerAlgebra/TateResolution/TateTower.lean` builds Tate's dependent
`ω`-tower in the form the *existence* half of Tag 09PN needs: the variables adjoined in degree
`n + 1` are indexed by **all** the cycles of degree `n` of the stage `n`, so the differential of a
new variable is its own index and acyclicity costs no homology computation. The price is that the
index sets are as large as the stage, and the resulting resolution is not degreewise finite.

The *finiteness* half of Tag 09PN asks for a resolution with finitely many generators in each
degree, over a Noetherian ring and for an algebra of finite type. That is a different tower: at
each step one adjoins a **finite** family of variables killing a finite family of cycles that
generates all of them over the coefficient algebra. This file builds that tower.

The two inputs are already available. Each finite stage of a chain of set-variable extensions is a
graded divided power polynomial algebra over the base of the chain, by
`DividedPowers.TateResolution.chainStagePresentation`; and over a Noetherian coefficient algebra
the degree-`m` cycles of such an algebra with finitely many variables in each degree are spanned by
a finite family, by `DividedPowers.TateResolution.exists_finite_spanning_cycles`. What this file
adds is the recursion that interleaves them, and the acyclicity argument that replaces
`DividedPowers.TateResolution.exists_tateCycle_eq`: a cycle is no longer *prescribed*, it is a
combination of prescribed cycles with coefficients of degree zero, and such a combination is the
boundary of the corresponding combination of the killing variables.

The recursion is made total before anything is proved about it. The family adjoined above a stage
is `DividedPowers.TateResolution.chosenCycleFinset`, which is a spanning family when one exists and
the *empty* family otherwise. So the tower is a plain recursion on `ℕ` with no proof carried along,
and — this is the point of the empty fallback — its index sets are finite **unconditionally**. That
in turn makes the presentation of every stage have finitely many variables in each degree, hence
its cycles finitely generated over a Noetherian base, hence the fallback never taken. Carrying the
spanning property through the recursion instead would need the presentation of the stage inside the
invariant, and the presentation is only available once the whole chain is.

## Main results

* `DividedPowers.TateResolution.exists_boundary_of_gradeZero_combination` — a combination with
  coefficients of degree zero of cycles killed by variables is a boundary. This is the acyclicity
  clause that replaces "every cycle is prescribed".

## Implementation notes

Every stage lives in the single universe `max u v`, for the reason recorded in `TateTower.lean`:
the carrier of a stage is produced by the construction and the next stage is built out of it.

The coefficients of a combination are taken in degree zero of the stage itself rather than in the
coefficient algebra `P`. The two agree — nothing of degree zero is adjoined by any step — but the
degree-zero spelling needs no `Algebra P` instance on the stage, so the tower can be defined and
its acyclicity proved with no reference to `P` at all. `P` enters only in
`hasFiniteSpanningCycles_finiteTateStage`, where `Algebra P` is supplied by
`DividedPowers.TateResolution.coefficientAlgebra`.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w y

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

attribute [local instance] TateDatum.dga TateDatum.compatible

section Boundary

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra Aᵢ d]

/-- **The differential is linear over coefficients of degree zero.** The Leibniz rule applied to a
degree-zero factor has one term killed by the differential's vanishing in degree zero, and the sign
of the surviving term is `(-1) ^ 0`. -/
public theorem map_mul_of_mem_grade_zero {m : ℕ} {p x : A} (hp : p ∈ Aᵢ 0) (hx : x ∈ Aᵢ m) :
    d (p * x) = p * d x := by
  rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := Aᵢ) (d := d) hp hx,
    IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := Aᵢ) (d := d) hp]
  simp

/-- **A combination with coefficients of degree zero of cycles killed by variables is a
boundary.** If the variable `T j` of degree `n + 1` has `v j` for boundary, then the boundary of
the corresponding combination of the `T j` is the combination of the `v j`, by linearity of the
differential over degree-zero coefficients, and that combination is homogeneous of degree `n + 1`.

So a family of variables whose prescribed cycles *span* the cycles of a degree kills all of them.
This is what makes the degreewise finite tower acyclic; the existence half of Tag 09PN instead
prescribes every cycle individually, which is what costs it degreewise finiteness. -/
@[stacks 09PN "a spanning family kills every cycle of its degree, degree-zero coefficients"]
public theorem exists_boundary_of_gradeZero_combination {J : Type y} (v T : J → A) (n : ℕ)
    (hT : ∀ j : J, T j ∈ Aᵢ (n + 1)) (hdT : ∀ j : J, d (T j) = v j)
    (s : Finset J) (c : J → A) (hc : ∀ j : J, c j ∈ Aᵢ 0) :
    ∃ b : A, b ∈ Aᵢ (n + 1) ∧ d b = ∑ j ∈ s, c j * v j := by
  refine ⟨∑ j ∈ s, c j * T j, Submodule.sum_mem _ fun j _ => ?_, ?_⟩
  · simpa using SetLike.GradedMul.mul_mem (hc j) (hT j)
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_mul_of_mem_grade_zero Aᵢ d (hc j) (hT j), hdT j]

end Boundary

end DividedPowers.TateResolution

end
