/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Depth and dimension of the support along a linear isomorphism

A linear isomorphism `M ≃ M'` of modules over a commutative ring preserves regular sequences, the
depth and the dimension of the support.

## Main results

* `isRegular_of_linearEquiv`: a sequence that is regular on `M` is regular on `M'`.
* `depth_eq_of_linearEquiv`: `M` and `M'` have the same depth at every ideal.
* `supportDim_eq_of_linearEquiv`: the supports of two isomorphic finite modules have the same
  dimension.
-/

@[expose] public section


open Module RingTheory.Sequence in
/-- The quotient `M ⧸ I•⊤` is functorial in `M` along a linear equivalence. -/
noncomputable def quotEquivOfEquiv {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') (I : Ideal R) :
    (M ⧸ I • (⊤ : Submodule R M)) ≃ₗ[R] (M' ⧸ I • (⊤ : Submodule R M')) := by
  apply Submodule.Quotient.equiv (I • ⊤) (I • ⊤) e
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

open Module RingTheory.Sequence in
/-- Regularity of a sequence transports along a linear equivalence. -/
theorem isRegular_of_linearEquiv {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') (rs : List R)
    (h : IsRegular M rs) : IsRegular M' rs := by
  rw [isRegular_iff] at h ⊢
  obtain ⟨hw, hprop⟩ := h
  refine ⟨⟨fun i hi => ?_⟩, ?_⟩
  · exact
      ((hw.regular_mod_prev i hi).of_injective
        (quotEquivOfEquiv e (Ideal.ofList (List.take i rs))).symm.toLinearMap
        (quotEquivOfEquiv e (Ideal.ofList (List.take i rs))).symm.injective)
  · intro heq
    apply hprop
    have hntM' : ¬Nontrivial (M' ⧸ Ideal.ofList rs • (⊤ : Submodule R M')) := by
      rw [Submodule.Quotient.nontrivial_iff]; push Not; exact heq.symm
    have : ¬Nontrivial (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) := fun hc =>
      hntM' ((quotEquivOfEquiv e (Ideal.ofList rs)).symm.toEquiv.nontrivial)
    rw [Submodule.Quotient.nontrivial_iff] at this; push Not at this; exact this.symm

open Module in
/-- Depth is invariant under a linear equivalence. -/
theorem depth_eq_of_linearEquiv {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (I : Ideal R) (e : M ≃ₗ[R] M') :
    Module.depthSup R I M = Module.depthSup R I M' := by
  unfold Module.depthSup
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rs, hlen, hmem, hreg⟩; exact ⟨rs, hlen, hmem, isRegular_of_linearEquiv e rs hreg⟩
  · rintro ⟨rs, hlen, hmem, hreg⟩; exact ⟨rs, hlen, hmem, isRegular_of_linearEquiv e.symm rs hreg⟩

open Module in
/-- Support dimension is invariant under a linear equivalence. -/
theorem supportDim_eq_of_linearEquiv {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [Module.Finite R M] [Module.Finite R M']
    (e : M ≃ₗ[R] M') : Module.supportDim R M = Module.supportDim R M' := by
  unfold Module.supportDim
  rw [Module.support_eq_zeroLocus, Module.support_eq_zeroLocus, e.annihilator_eq]

end
