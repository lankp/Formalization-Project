/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Filtration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.Basic

@[expose] public section

/-!
# Perfectness along a finite filtration

Let `R` be a ring and let `D(R)` be the derived category of `R`-modules. [Stacks, Tag 066R],
`DCAG.Perfect.isPerfect_of_distinguished`, says that perfectness is a two-out-of-three
property along a distinguished triangle. Iterating it gives the statement that the stupid
filtration argument of the Stacks project uses over and over: **an object carrying a finite
filtration whose graded pieces are perfect is itself perfect.**

Two indexings of "finite filtration" are recorded, because both occur. The increasing one starts
at a zero object and builds up, `0 = L_0 → L_1 → ⋯ → L_n = K`, which is the shape a filtration
by subobjects of an abelian category leaves behind in the derived category. The decreasing one
starts at `K` and exhausts it, `K = L_0 ← L_1 ← ⋯ ← L_n = 0`, which is the shape of the stupid
filtration `σ^{≥ q}` of a bounded complex. In both cases the graded pieces `G_i` are the third
objects of the distinguished triangles, and the inductive step is the same component of
[Stacks, Tag 066R].

The filtration is not asked for as a predicate on the object, and deliberately so: a one-step
filtration `0 → K` has `K` itself as its only graded piece, so "admits a finite filtration with
perfect graded pieces" is *equivalent* to perfectness and would be no reduction at all. The
content is in the implication, applied to a filtration whose graded pieces are given by something
other than `K` — for the stupid filtration of a complex, by the shifted terms.

A zero object is perfect, which is the base case of both inductions; it is recorded separately as
`DCAG.Perfect.isPerfect_of_isZero`, the zero complex being a bounded complex of finite
projective modules.

## Main results

* `DCAG.Perfect.isPerfect_of_isZero`: a zero object of `D(R)` is perfect.

## References

* [Stacks Project, Tag 066R](https://stacks.math.columbia.edu/tag/066R)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

/-- A zero object of `D(R)` is perfect: the zero complex is a bounded complex of finite projective
modules, and it represents every zero object. -/
theorem isPerfect_of_isZero {R : Type u} [Ring R]
    (K : DerivedCategory (ModuleCat.{v} R)) (hK : IsZero K) : IsPerfect K := by
  let P : CochainComplex (ModuleCat.{v} R) ℤ := HomologicalComplex.zero
  have hP : IsZero P := HomologicalComplex.isZero_zero
  have hPX (i : ℤ) : IsZero (P.X i) := (HomologicalComplex.eval _ _ i).map_isZero hP
  have (i : ℤ) : Subsingleton (P.X i) := ModuleCat.isZero_iff_subsingleton.mp (hPX i)
  exact ⟨P, 0, 0, (CochainComplex.isStrictlyGE_iff _ _).2 fun i _ => hPX i,
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i _ => hPX i, fun _ => inferInstance,
    fun _ => inferInstance, ⟨hK.iso (DerivedCategory.Q.map_isZero hP)⟩⟩

end DCAG.Perfect

end
