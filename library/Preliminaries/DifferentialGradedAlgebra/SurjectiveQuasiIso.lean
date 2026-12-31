/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.CochainComplex
public import Preliminaries.DifferentialGradedAlgebra.Module.Bijective
public import Preliminaries.HomologicalAlgebra.ModuleCatSurjectiveQuasiIso

/-!
# Surjective quasi-isomorphisms of differential graded modules

The kernel of a surjective quasi-isomorphism of differential graded modules is acyclic.

## Main results

* `DifferentialGradedModule.Hom.exists_d_eq_of_surjective_of_quasiIso`: the kernel is acyclic.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §1.3.
* [Stacks Project, Tag 09JK](https://stacks.math.columbia.edu/tag/09JK)
-/

public section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, v} R}

variable {U V : DifferentialGradedModule.{u, v, w} B}

/-- The kernel of a surjective quasi-isomorphism `β : U ⟶ V` is acyclic: a cocycle `z` of degree
`n + 1` with `β z = 0` is the differential of an element `y` of degree `n` with `β y = 0`. -/
theorem Hom.exists_d_eq_of_surjective_of_quasiIso (β : U ⟶ V)
    (hβ : Function.Surjective β.toFun) (hβq : QuasiIso ((forgetToCochainComplex B).map β))
    {n : ℤ} {z : U.M} (hz : z ∈ U.grading (n + 1)) (hdz : U.d z = 0) (hβz : β.toFun z = 0) :
    ∃ y ∈ U.grading n, β.toFun y = 0 ∧ U.d y = z := by
  have hepi : Epi ((forgetToCochainComplex B).map β) :=
    HomologicalComplex.epi_of_epi_f _ fun i ↦ (ModuleCat.epi_iff_surjective _).2 fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := Hom.exists_mem_grading_of_surjective hβ y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨y, hβy, hdy⟩ := HomologicalComplex.exists_d_eq_of_epi_of_quasiIso
    ((forgetToCochainComplex B).map β) (i := n) (j := n + 1) (k := n + 1 + 1) (by simp) (by simp)
    (⟨z, hz⟩ : U.grading (n + 1))
    (Subtype.ext ((toCochainComplex_d_apply U rfl _).trans hdz)) (Subtype.ext hβz)
  exact ⟨(y : U.grading n).1, (y : U.grading n).2, congrArg Subtype.val hβy,
    (toCochainComplex_d_apply U rfl y).symm.trans (congrArg Subtype.val hdy)⟩

end DifferentialGradedModule
