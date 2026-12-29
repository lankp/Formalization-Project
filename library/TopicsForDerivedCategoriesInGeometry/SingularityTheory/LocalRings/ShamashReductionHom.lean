/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.LengthSubquotient
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.HomSequence
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.ShamashReduction

/-!
# Linear maps out of the reduction of a complex modulo an element

For a complex $U$ of $Q$-modules, $f \in Q$ and a module $K$ over $Q/(f)$, the complexes
$\operatorname{Hom}_{Q/(f)}(U / f U, K)$ and $\operatorname{Hom}_Q(U, K)$ are identified by
composition with the projections $U_j \to U_j / f U_j$.

## Main results

* `ChainComplex.Shamash.length_homSeqCohomology_reduceMap`: their cohomology has the same length.

## Tags

change of rings, reduction
-/

@[expose] public section

universe u v w

namespace ChainComplex.Shamash

variable {Q : Type u} [CommRing Q] {f : Q} {U : ℕ → Type v} [∀ j, AddCommGroup (U j)]
  [∀ j, Module Q (U j)] (K : Type w) [AddCommGroup K] [Module (Q ⧸ Ideal.span {f}) K]
  [Module Q K] [IsScalarTower Q (Q ⧸ Ideal.span {f}) K]

variable (f U) in
/-- Composition with the projection $U_j \to U_j / f U_j$, from the linear maps over $Q/(f)$ out
of $U_j / f U_j$ to the `Q`-linear maps out of $U_j$. -/
noncomputable def reductionHom (j : ℕ) :
    (Reduction f U j →ₗ[Q ⧸ Ideal.span {f}] K) →ₗ[Q ⧸ Ideal.span {f}] (U j →ₗ[Q] K) where
  toFun α := α.restrictScalars Q ∘ₗ Submodule.mkQ _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `Q`-linear map $U_j\to K$ given by a $Q/(f)$-linear map $\alpha\colon U_j/fU_j\to K$ sends
`x` to the value of $\alpha$ at the class of `x`. -/
@[simp]
theorem reductionHom_apply (j : ℕ) (α : Reduction f U j →ₗ[Q ⧸ Ideal.span {f}] K) (x : U j) :
    reductionHom f U K j α x = α (Submodule.Quotient.mk x) := rfl

/-- A linear map out of $U_j / f U_j$ is determined by its composition with the projection. -/
theorem reductionHom_injective (j : ℕ) : Function.Injective (reductionHom f U K j) := by
  intro α β h
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact LinearMap.congr_fun h x

variable {K} in
/-- A `Q`-linear map from $U_j$ to a module killed by `f` descends to $U_j / f U_j$. -/
noncomputable def descend (hK : ∀ k : K, f • k = 0) {j : ℕ} (β : U j →ₗ[Q] K) :
    Reduction f U j →ₗ[Q ⧸ Ideal.span {f}] K :=
  LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (Submodule.liftQ _ β (by
      rw [Submodule.ideal_span_singleton_smul]
      rintro _ ⟨x, -, rfl⟩
      change β (f • x) = 0
      rw [map_smul, hK]))

variable {K} in
/-- For a module `K` killed by `f`, the map $U_j/fU_j\to K$ induced by a `Q`-linear map
$\beta\colon U_j\to K$ sends the class of `x` to $\beta(x)$. -/
@[simp]
theorem descend_mk (hK : ∀ k : K, f • k = 0) {j : ℕ} (β : U j →ₗ[Q] K) (x : U j) :
    descend hK β (Submodule.Quotient.mk x) = β x := rfl

variable {K} in
/-- For a module `K` killed by `f`, the composite of the projection $U_j\to U_j/fU_j$ with the map
induced by a `Q`-linear map $\beta\colon U_j\to K$ is $\beta$. -/
@[simp]
theorem reductionHom_descend (hK : ∀ k : K, f • k = 0) {j : ℕ} (β : U j →ₗ[Q] K) :
    reductionHom f U K j (descend hK β) = β := rfl

variable (del : ∀ j, U (j + 1) →ₗ[Q] U j)

/-- Composition with the projections $U_j\to U_j/fU_j$ commutes with the differentials of
$\operatorname{Hom}_{Q/(f)}(U/fU,K)$ and $\operatorname{Hom}_Q(U,K)$. -/
theorem reductionHom_comp_reduceMap (j : ℕ) (α : Reduction f U j →ₗ[Q ⧸ Ideal.span {f}] K) :
    reductionHom f U K (j + 1) (α ∘ₗ reduceMap f (del j)) = reductionHom f U K j α ∘ₗ del j :=
  rfl

variable {K} in
/-- For a module `K` over $Q/(f)$, the cohomology of $\operatorname{Hom}_{Q/(f)}(U / f U, K)$ and
of $\operatorname{Hom}_Q(U, K)$ have the same length, over $Q/(f)$ and over `Q`. -/
theorem length_homSeqCohomology_reduceMap (hK : ∀ k : K, f • k = 0) (j : ℕ) :
    Module.length (Q ⧸ Ideal.span {f})
        (Module.homSeqCohomology (Reduction f U) (fun j ↦ reduceMap f (del j)) K j) =
      Module.length Q (Module.homSeqCohomology U del K j) := by
  have hZ : (LinearMap.ker (Module.homSeqD (Reduction f U)
      (fun j ↦ reduceMap f (del j)) K j)).map (reductionHom f U K j) =
      (LinearMap.ker (LinearMap.lcomp (Q ⧸ Ideal.span {f}) K (del j))) := by
    refine Submodule.ext fun β ↦ ⟨?_, fun hβ ↦ ?_⟩
    · rintro ⟨α, hα, rfl⟩
      have hα' : α ∘ₗ reduceMap f (del j) = 0 := by
        rwa [SetLike.mem_coe, LinearMap.mem_ker, Module.homSeqD_apply] at hα
      change reductionHom f U K j α ∘ₗ del j = 0
      rw [← reductionHom_comp_reduceMap, hα', map_zero]
    · have hβ' : β ∘ₗ del j = 0 := hβ
      refine ⟨descend hK β, ?_, reductionHom_descend hK β⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Module.homSeqD_apply]
      apply reductionHom_injective K (j + 1)
      rw [reductionHom_comp_reduceMap, reductionHom_descend, hβ', map_zero]
  have hN : ∃ N' : Submodule (Q ⧸ Ideal.span {f}) (U j →ₗ[Q] K),
      (Module.homSeqCoboundaries (Reduction f U) (fun j ↦ reduceMap f (del j)) K j).map
        (reductionHom f U K j) = N' ∧
      N'.restrictScalars Q = Module.homSeqCoboundaries U del K j := by
    rcases j with _ | i
    · exact ⟨⊥, Submodule.map_bot _, rfl⟩
    · refine ⟨LinearMap.range (LinearMap.lcomp (Q ⧸ Ideal.span {f}) K (del i)),
        Submodule.ext fun β ↦ ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
        exact ⟨reductionHom f U K i α, rfl⟩
      · rintro ⟨γ, rfl⟩
        exact ⟨_, ⟨descend hK γ, rfl⟩, rfl⟩
  obtain ⟨N', hN', hN'Q⟩ := hN
  rw [Module.length_subquotient_congr (reductionHom f U K j) (reductionHom_injective K j) hZ hN',
    Module.length_subquotient_restrictScalars Q Ideal.Quotient.mk_surjective, hN'Q]
  rfl

end ChainComplex.Shamash
