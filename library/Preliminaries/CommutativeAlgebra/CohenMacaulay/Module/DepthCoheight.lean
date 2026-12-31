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
# Good elements: definitions, and the depth-coheight bound

Throughout, `R` is a Noetherian local ring with maximal ideal `m` and `M` is a finite, i.e.
finitely generated, `R`-module. We write `Supp M` for the support of `M`, `dim X` for the Krull
dimension of a subset `X ⊆ Spec R`, `depth M` for the `m`-depth of `M`, and
`V(a₁, …, aₙ) = {p ∈ Spec R | a₁, …, aₙ ∈ p}`.

## Definitions

* A finite `R`-module `M` over a Noetherian local ring `R` is *Cohen-Macaulay* if
  `dim (Supp M) = depth M` (Stacks 00N3). This is `IsCohenMacaulayModule R M`, defined as
  `depth M = krullDim (Supp M)`, with `Module.supportDim R M = krullDim (Supp M)`.
* A sequence `f₁, …, f_d ∈ m` is an *`M`-regular sequence* if for each `i` multiplication by
  `fᵢ` on `M / (f₁, …, f_{i-1}) M` is injective and `M / (f₁, …, f_d) M` is nonzero; this is
  `RingTheory.Sequence.IsRegular M f`.
* *Setup* (Stacks 00N2): `M` is a Cohen-Macaulay finite `R`-module and `f₁, …, f_d ∈ m` is an
  `M`-regular sequence with `d = dim (Supp M)`.
* *Good element* (Stacks 00N2): under the setup, `g ∈ m` is *good* for `(M, f₁, …, f_d)` if
  `dim (Supp M ∩ V(g, f₁, …, fᵢ)) = d - i - 1` for all `i = 0, …, d-1`.

## Main results

The main theorem on good elements, Stacks 00N4, is
`isCohenMacaulayModule_quotient_of_isGoodElement` in
`Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement`.
-/

@[expose] public section

/-! ### Regularity of a good element -/

-- ===========================================================================
-- Stacks 0AUJ and Cohen–Macaulay equidimensionality:
-- `supportDim_le_coheight_of_isCohenMacaulayModule`.
--
-- This is the input for conjunct (a): Stacks 0AUJ, `depth M ≤ dim(R/p)` for `p ∈ Ass M`,
-- proved by induction on `depth M` along an `M`-regular element and combined with the CM
-- equality `depth M = supportDim M`.
--
-- The induction is `depthSup_le_coheight_of_depthSup_le`, its assembly into 0AUJ is
-- `depthSup_le_coheight_of_mem_associatedPrimes`, and the CM form is
-- `supportDim_le_coheight_of_isCohenMacaulayModule`. The induction uses:
--
--   (A) `depth_quotient_succ_of_isSMulRegular`  (depth drops by 1: Stacks 00LF/Rees)
--   (B) `exists_isSMulRegular_of_depth_pos`      (depth > 0 ⟹ ∃ M-regular x ∈ m)
--   (D) `exists_associatedPrime_quotient_gt`     (Ass-of-quotient strict containment)
--   (F) `depth_ne_top`                           (depth is finite for finite M)
--
-- The depth recursion is built off the
-- `sSup`-over-`RingTheory.Sequence.IsRegular` definition of `Module.depthSup`
-- (bridge `RingTheory.Sequence.isRegular_cons_iff`); `Order.coheight_add_one_le`
-- supplies the strict drop of coheight.
-- ===========================================================================

-- ===========================================================================
-- Infrastructure for the Rees exchange lemma (prime avoidance + strong induction).
-- ===========================================================================

-- ===========================================================================
-- Helper infrastructure for conjunct (b2): CM-quotient by a regular sequence,
-- LinearEquiv transport of depth/supportDim/regularity, and quotient algebra.
-- ===========================================================================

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
