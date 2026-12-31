/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/FieldTheory/DirectedSubfields.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Pi
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Directed families of intermediate fields and coordinate subspaces

Let `K/k` be a field extension and let `(K_α)` be a nonempty family of intermediate fields that is
directed downwards and has the intersection `k`. A subspace `V` of `K^n` contains a nonzero vector
with coordinates in `k` if and only if, for every `α`, it contains one with coordinates in `K_α`.

## Main definitions

* `coordSubset`: the vectors of `K^n` with coordinates in an intermediate field.

## Main results

* `nonzeroSubset_inter_coordSubset_iff_of_iInf_eq_bot`: the statement above.

## References

* [Stacks Project, Tag 07P3](https://stacks.math.columbia.edu/tag/07P3)
* [EGA, 0 21.8.1]
-/

@[expose] public section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The set `F^n` of the vectors of `K^n` with coordinates in the intermediate field `F`. -/
def coordSubset (n : ℕ) (F : IntermediateField k K) : Set (Fin n → K) :=
  {x | ∀ i, x i ∈ F}

/-- A subset of `K^n` that contains a nonzero vector. -/
def NonzeroSubset {n : ℕ} (S : Set (Fin n → K)) : Prop :=
  ∃ v ∈ S, v ≠ 0

/-- If `F ≤ F'`, then `F^n ⊆ F'^n`. -/
theorem coordSubset_mono {n : ℕ} {F F' : IntermediateField k K} (hF : F ≤ F') :
    coordSubset n F ⊆ coordSubset n F' := fun _ hx i ↦ hF (hx i)

namespace IntermediateField

/-- An element belongs to the infimum of a family of intermediate fields if and only if it belongs
to each of them. -/
theorem mem_iInf {ι : Sort*} {S : ι → IntermediateField k K} {x : K} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by
  rw [← SetLike.mem_coe, IntermediateField.coe_iInf]
  simp only [Set.mem_iInter, SetLike.mem_coe]

end IntermediateField

/-- A vector is zero if its last coordinate and the vector of the others are zero. -/
private theorem eq_zero_of_last_eq_zero_of_comp_castSucc_eq_zero {M : Type*} [Zero M] {n : ℕ}
    {x : Fin (n + 1) → M} (hl : x (Fin.last n) = 0) (hp : x ∘ Fin.castSucc = 0) : x = 0 := by
  funext i
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · simpa using hl
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    simpa using congrFun hp j

/-- The inductive step below if some `K_α` satisfies: a vector of `V` with coordinates in `K_α` is
zero if its last coordinate is. -/
private theorem exists_ne_zero_mem_coordSubset_bot_of_forall_eq_zero {A : Type*}
    {Kα : A → IntermediateField k K} (hinf : ⨅ α, Kα α = ⊥) (hdir : Directed (· ≥ ·) Kα)
    {n : ℕ} {V : Submodule K (Fin (n + 1) → K)}
    (h : ∀ α, ∃ v ∈ (V : Set (Fin (n + 1) → K)) ∩ coordSubset _ (Kα α), v ≠ 0) (αs : A)
    (hkey : ∀ w ∈ V, (∀ i, w i ∈ Kα αs) → w (Fin.last n) = 0 → w = 0) :
    ∃ v ∈ (V : Set (Fin (n + 1) → K)) ∩ coordSubset _ (⊥ : IntermediateField k K), v ≠ 0 := by
  have hnorm (γ : A) (hγ : Kα γ ≤ Kα αs) :
      ∃ w : Fin (n + 1) → K, w ∈ V ∧ (∀ i, w i ∈ Kα γ) ∧ w (Fin.last n) = 1 := by
    obtain ⟨w, ⟨hwV, hwc⟩, hw0⟩ := h γ
    have hwlast : w (Fin.last n) ≠ 0 := fun hwl ↦ hw0 (hkey w hwV (fun i ↦ hγ (hwc i)) hwl)
    exact ⟨(w (Fin.last n))⁻¹ • w, V.smul_mem _ hwV,
      fun i ↦ mul_mem (inv_mem (hwc _)) (hwc i), by simp [hwlast]⟩
  obtain ⟨w0, hw0V, hw0c, hw0last⟩ := hnorm αs le_rfl
  refine ⟨w0, ⟨hw0V, fun i ↦ ?_⟩, fun hw0 ↦ by simp [hw0] at hw0last⟩
  rw [← hinf, IntermediateField.mem_iInf]
  intro β
  obtain ⟨γ, hγαs, hγβ⟩ := hdir αs β
  obtain ⟨w, hwV, hwc, hwlast⟩ := hnorm γ hγαs.le
  have hw : w = w0 := sub_eq_zero.mp (hkey _ (V.sub_mem hwV hw0V)
    (fun j ↦ sub_mem (hγαs.le (hwc j)) (hw0c j)) (by simp [hwlast, hw0last]))
  exact hw ▸ hγβ.le (hwc i)

/-- Let `(K_α)` be a nonempty directed family of intermediate fields with intersection `k`. If a
subspace `V` of `K^n` contains, for every `α`, a nonzero vector with coordinates in `K_α`, then it
contains one with coordinates in `k`. -/
theorem exists_ne_zero_mem_coordSubset_bot {A : Type*} [Nonempty A]
    (Kα : A → IntermediateField k K) (hinf : ⨅ α, Kα α = ⊥) (hdir : Directed (· ≥ ·) Kα)
    {n : ℕ} (V : Submodule K (Fin n → K))
    (h : ∀ α, ∃ v ∈ (V : Set (Fin n → K)) ∩ coordSubset _ (Kα α), v ≠ 0) :
    ∃ v ∈ (V : Set (Fin n → K)) ∩ coordSubset _ (⊥ : IntermediateField k K), v ≠ 0 := by
  induction n with
  | zero =>
    obtain ⟨v, _, hv0⟩ := h (Classical.arbitrary A)
    exact absurd (Subsingleton.elim v 0) hv0
  | succ n ih =>
    set last : Fin (n+1) := Fin.last n
    set proj : (Fin (n+1) → K) →ₗ[K] (Fin n → K) := LinearMap.funLeft K K Fin.castSucc
    set L : Submodule K (Fin (n+1) → K) :=
      V ⊓ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ ↦ K) last)
    set L' : Submodule K (Fin n → K) := L.map proj
    by_cases hcase : ∀ α, ∃ v ∈ (L' : Set (Fin n → K)) ∩ coordSubset _ (Kα α), v ≠ 0
    · obtain ⟨y', ⟨⟨y, ⟨hyV, hylast⟩, hyproj⟩, hy'k⟩, hy'0⟩ := ih L' hcase
      refine ⟨y, ⟨hyV, fun i ↦ ?_⟩, fun hy ↦ hy'0 (by rw [← hyproj, hy, map_zero])⟩
      rcases eq_or_ne i last with rfl | hi
      · exact (show y last = 0 from hylast) ▸ zero_mem _
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        exact (show y' j = y j.castSucc by rw [← hyproj]; rfl) ▸ hy'k j
    · rw [not_forall] at hcase
      obtain ⟨αs, hαs⟩ := hcase
      refine exists_ne_zero_mem_coordSubset_bot_of_forall_eq_zero hinf hdir h αs
        fun w hwV hwc hwl ↦ ?_
      by_contra hne
      exact hαs ⟨proj w, ⟨Submodule.mem_map_of_mem (⟨hwV, hwl⟩ : w ∈ L), fun j ↦ hwc _⟩,
        fun hpw ↦ hne (eq_zero_of_last_eq_zero_of_comp_castSucc_eq_zero hwl hpw)⟩

/-- Let `(K_α)` be a nonempty directed family of intermediate fields with intersection `k`. A
subspace `V` of `K^n` meets `k^n` in a nonzero vector if and only if it meets every `K_α^n` in a
nonzero vector. -/
@[stacks 07P3, ega "0 21.8.1"]
theorem nonzeroSubset_inter_coordSubset_iff_of_iInf_eq_bot {A : Type*} [Nonempty A]
    (Kα : A → IntermediateField k K)
    (hinf : ⨅ α, Kα α = ⊥)
    (hdir : ∀ α α', ∃ α'', Kα α'' ≤ Kα α ⊓ Kα α')
    (n : ℕ) (V : Submodule K (Fin n → K)) :
    NonzeroSubset ((V : Set (Fin n → K)) ∩ coordSubset n (⊥ : IntermediateField k K)) ↔
    ∀ α, NonzeroSubset ((V : Set (Fin n → K)) ∩ coordSubset n (Kα α)) := by
  have hdir' : Directed (· ≥ ·) Kα := fun a b ↦ by
    obtain ⟨c, hc⟩ := hdir a b
    exact ⟨c, (le_inf_iff.mp hc).1, (le_inf_iff.mp hc).2⟩
  unfold NonzeroSubset
  exact ⟨fun ⟨v, hv, hv0⟩ _ ↦
      ⟨v, Set.inter_subset_inter subset_rfl (coordSubset_mono bot_le) hv, hv0⟩,
    exists_ne_zero_mem_coordSubset_bot Kα hinf hdir' V⟩
