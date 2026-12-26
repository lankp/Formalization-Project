/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.ExtOfExact
public import FourierMukai.ForStacks.Algebra.DifferentialGraded.HypersurfaceResolution
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Ext of the residue field over a hypersurface quotient

Let $(Q, \mathfrak n, k)$ be a local ring, $f \in Q$ and $R = Q/(f)$.  From a resolution
$U \to k$ by free $Q$-modules, for a regular element $f$, with a square-zero homotopy $\sigma$
between $f$ and $0$ such that $\sigma(U) \subseteq \mathfrak n U$, the complex $G$ of
`ChainComplex.Shamash` is a resolution of $k$ over $R$, and
$\operatorname{Hom}_R(G, k)$ is a product of shifted copies of $\operatorname{Hom}_Q(U, k)$.  Hence
$\operatorname{Ext}^n_R(k, k) \cong \bigoplus_{2i \le n} \operatorname{Ext}^{n-2i}_Q(k, k)$, stated
for lengths.

## Main results

* `IsLocalRing.length_ext_residueField_quotient_span_singleton`: the lengths of the Ext modules.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 3.1.2 and Proposition 3.3.5.

## Tags

Ext, hypersurface, change of rings
-/

public section

universe u

open CategoryTheory Abelian IsLocalRing ChainComplex.Shamash Finset

namespace IsLocalRing

variable {Q : Type u} [CommRing Q] [IsLocalRing Q]

/-- The map from `Q` to the residue field of a local quotient $Q/I$ is the composition of the
quotient map with the residue map. -/
theorem algebraMap_residueField_quotient_apply {Q : Type*} [CommRing Q] (I : Ideal Q)
    [IsLocalRing (Q ⧸ I)] (a : Q) :
    algebraMap Q (ResidueField (Q ⧸ I)) a = residue (Q ⧸ I) (Ideal.Quotient.mk I a) := by
  rw [IsScalarTower.algebraMap_apply Q (Q ⧸ I) (ResidueField (Q ⧸ I)), ResidueField.algebraMap_eq,
    Ideal.Quotient.algebraMap_eq]

/-- The maximal ideal of a local ring `Q` annihilates the residue field of a local quotient of
`Q`. -/
theorem smul_residueField_quotient_eq_zero (I : Ideal Q) [IsLocalRing (Q ⧸ I)] {a : Q}
    (ha : a ∈ maximalIdeal Q) (c : ResidueField (Q ⧸ I)) : a • c = 0 := by
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmk : Ideal.Quotient.mk I a ∈ maximalIdeal (Q ⧸ I) :=
    (mem_maximalIdeal _).mpr ((map_mem_nonunits_iff (Ideal.Quotient.mk I) a).mpr
      ((mem_maximalIdeal a).mp ha))
  rw [Algebra.smul_def, algebraMap_residueField_quotient_apply]
  rw [(residue_eq_zero_iff _).mpr hmk, zero_mul]

variable (f : Q) [IsLocalRing (Q ⧸ Ideal.span {f})] (U : ℕ → Type u) [∀ j, AddCommGroup (U j)]
  [∀ j, Module Q (U j)]

/-- If a `Q`-linear map $\sigma \colon U_i \to U_j$ has image in $\mathfrak n U_j$, then every
linear map from $U_j / f U_j$ to the residue field of $Q/(f)$ vanishes on the image of the
reduction of $\sigma$. -/
theorem comp_reduceMap_eq_zero_of_mem_maximalIdeal_smul_top {i j : ℕ} (σ : U i →ₗ[Q] U j)
    (hσ : ∀ x : U i, σ x ∈ maximalIdeal Q • (⊤ : Submodule Q (U j)))
    (α : Reduction f U j →ₗ[Q ⧸ Ideal.span {f}] ResidueField (Q ⧸ Ideal.span {f})) :
    α ∘ₗ reduceMap f σ = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.comp_apply, reduceMap_mk, LinearMap.zero_apply]
  refine Submodule.smul_induction_on (hσ x) (fun a ha z _ ↦ ?_) fun z₁ z₂ h₁ h₂ ↦ ?_
  · have h := (α.restrictScalars Q).map_smul a (Submodule.Quotient.mk z)
    exact h.trans (smul_residueField_quotient_eq_zero _ ha _)
  · rw [Submodule.Quotient.mk_add, map_add, h₁, h₂, add_zero]

variable [∀ j, Module.Free Q (U j)]
  (del : ∀ j, U (j + 1) →ₗ[Q] U j) (sig : ∀ j, U j →ₗ[Q] U (j + 1))
  (ε : U 0 →ₗ[Q] ResidueField (Q ⧸ Ideal.span {f}))

/-- **Ext of the residue field over a hypersurface quotient.**  Let `Q` be a local ring, `f` an
regular element and $R = Q/(f)$, with residue field `k`.  Let $U \to k$ be a resolution by free
`Q`-modules, and $\sigma \colon U_j \to U_{j+1}$ maps with
$\partial\sigma + \sigma\partial = f$, $\sigma^2 = 0$ and $\sigma(U) \subseteq \mathfrak n U$.
Then the length of $\operatorname{Ext}^n_R(k, k)$ is the sum of the lengths of
$\operatorname{Ext}^j_Q(k, k)$ over the $j \le n$ with $j \equiv n \bmod 2$
([Avr98, Proposition 3.3.5 (2)] for the residue field, read off
$\operatorname{Hom}_R(G, k)$ for the resolution $G$ of [Avr98, Example 3.1.2]). -/
theorem length_ext_residueField_quotient_span_singleton
    (hdd : ∀ j, del j ∘ₗ del (j + 1) = 0) (hss : ∀ j, sig (j + 1) ∘ₗ sig j = 0)
    (hds0 : del 0 ∘ₗ sig 0 = f • LinearMap.id)
    (hds : ∀ j, del (j + 1) ∘ₗ sig (j + 1) + sig j ∘ₗ del j = f • LinearMap.id)
    (hreg : IsSMulRegular Q f)
    (hexact : ∀ j, LinearMap.range (del (j + 1)) = LinearMap.ker (del j))
    (hexact₀ : LinearMap.range (del 0) = LinearMap.ker ε) (hsurj : Function.Surjective ε)
    (hσ : ∀ (j : ℕ) (x : U j), sig j x ∈ maximalIdeal Q • (⊤ : Submodule Q (U (j + 1))))
    (n : ℕ) :
    Module.length (Q ⧸ Ideal.span {f}) (Ext.{u}
        (ModuleCat.of (Q ⧸ Ideal.span {f}) (ResidueField (Q ⧸ Ideal.span {f})))
        (ModuleCat.of (Q ⧸ Ideal.span {f}) (ResidueField (Q ⧸ Ideal.span {f}))) n) =
      ∑ j ∈ range (n + 1), if (n + j) % 2 = 0 then
        Module.length Q (Ext.{u} (ModuleCat.of Q (ResidueField (Q ⧸ Ideal.span {f})))
          (ModuleCat.of Q (ResidueField (Q ⧸ Ideal.span {f}))) j) else 0 := by
  classical
  have hε : ε ∘ₗ del 0 = 0 := LinearMap.range_le_ker_iff.mp hexact₀.le
  obtain ⟨hfree, h1, h2, h3⟩ := DifferentialGraded.LeftModule.shamash_exact del sig hdd hss hds0 hds
    ε hexact hexact₀ hsurj hreg
  have hfK := DifferentialGraded.LeftModule.smul_eq_zero_of_module_quotient (f := f)
    (M := ResidueField (Q ⧸ Ideal.span {f}))
  rw [ModuleCat.length_ext_eq_of_exact (fun n ↦ ChainComplex.Shamash.grade (Q ⧸ Ideal.span {f})
    (Reduction f U) n)
      (d (fun j ↦ reduceMap f (del j)) (fun j ↦ reduceMap f (sig j)))
      (ResidueField (Q ⧸ Ideal.span {f})) (fun n ↦ LinearMap.range_le_ker_iff.mp (h1 n).le)
      (augmentation (descend hfK ε)) (LinearMap.range_le_ker_iff.mp h2.le) h1 h2 h3 n,
    length_homSeqCohomology
      (fun j ↦ comp_reduceMap_eq_zero_of_mem_maximalIdeal_smul_top f U (sig j) (hσ j)) n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [length_homSeqCohomology_reduceMap del hfK j,
    ModuleCat.length_ext_eq_of_exact U del (ResidueField (Q ⧸ Ideal.span {f})) hdd ε hε hexact
      hexact₀ hsurj j]

end IsLocalRing
