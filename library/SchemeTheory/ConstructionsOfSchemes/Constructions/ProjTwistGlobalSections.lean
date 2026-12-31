/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTwistGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.ProjTwists.Basic

/-!
# Global sections from degree-zero and twisted homogeneous elements

Let `S = ⨁_{d ≥ 0} 𝒮 d` be a graded ring and `M = ⨁_{i ∈ ℤ} 𝒨 i` a graded `S`-module. The twist
`M(n)`, which is `M` with the grading shifted by `n`, is a graded module, and its canonical map from
the part of degree zero is the map `Mₙ → Γ(Proj 𝒮, M(n)~)`.

## Main definitions

* `DCAG.GradedModule.shiftedGradingDecomposition`: The shift of a direct-sum decomposition is a
  direct-sum decomposition: reindexing the pieces by the translation `i ↦ i - n` of `ℤ` is an
  additive equivalence of direct sums over the identity of the ambient module.
* `DCAG.GradedModule.shiftedGradingGradedSMul`: A graded ring acts on the shift of a graded module
  compatibly with the gradings: the degree of `a • x` for `a` of degree `i` and `x` of degree `j` in
  `M(n)` is `(i + j) + n`.

## References

* [Stacks Project, Tag 0AG1](https://stacks.math.columbia.edu/tag/0AG1)
* [Stacks Project, Tag 0AG2](https://stacks.math.columbia.edu/tag/0AG2)
-/

@[expose] public noncomputable section

namespace DCAG.GradedModule

open DirectSum
open DCAG.GradedLocalization

universe u v w t

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]

/-- The shift of a direct-sum decomposition is a direct-sum decomposition: reindexing the
pieces by the translation `i ↦ i - n` of `ℤ` is an additive equivalence of direct sums over
the identity of the ambient module. -/
noncomputable instance shiftedGradingDecomposition (n : ℤ) :
    Decomposition (shiftedGrading 𝒨 n) := by
  classical
  let D : M ≃+ ⨁ i, 𝒨 (i + n) :=
    (decomposeAddEquiv 𝒨).trans (DirectSum.equivCongrLeft (Equiv.subRight n))
  have h : D.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom (shiftedGrading 𝒨 n)) = .id _ := by
    refine DirectSum.addHom_ext fun i x ↦ ?_
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    exact (congrArg (DirectSum.equivCongrLeft (Equiv.subRight n))
      (decompose_coe 𝒨 (i := i + n) x)).trans
        (DirectSum.equivCongrLeft_of (β := fun j ↦ 𝒨 j) (h := Equiv.subRight n) (k := i) x)
  exact Decomposition.ofAddHom _ D.toAddMonoidHom
    (AddMonoidHom.ext fun m ↦ D.injective (DFunLike.congr_fun h (D m))) h

/-- A graded ring acts on the shift of a graded module compatibly with the gradings: the degree
of `a • x` for `a` of degree `i` and `x` of degree `j` in `M(n)` is `(i + j) + n`. -/
instance shiftedGradingGradedSMul (n : ℤ) :
    SetLike.GradedSMul 𝒮 (shiftedGrading 𝒨 n) := by
  refine ⟨fun {i j a b} ha hb ↦ ?_⟩
  have h := SetLike.GradedSMul.smul_mem (A := 𝒮) (B := 𝒨) ha hb
  change a • b ∈ 𝒨 ((i : ℤ) + (j + n)) at h
  change a • b ∈ 𝒨 (((i : ℤ) + j) + n)
  simpa only [add_assoc] using h

end DCAG.GradedModule

add_to_stacks 0AG1
  DCAG.AlgebraicGeometry.ProjStalkGlobalSections.degreeZeroToGlobalSections
