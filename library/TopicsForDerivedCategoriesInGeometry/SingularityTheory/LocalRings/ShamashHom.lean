/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Preliminaries.CommutativeAlgebra.LengthSubquotient
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.HomSequence
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.ShamashComplex

/-!
# Linear maps out of the complex of a square-zero homotopy

Let $G$ be the complex of `ChainComplex.Shamash` for $(T, \partial, \sigma)$ and $K$ a module such
that every linear map $T_{j+1} \to K$ vanishes on the image of $\sigma$.  Then the complex
$\operatorname{Hom}(G, K)$ is the product of shifted copies of $\operatorname{Hom}(T, K)$:
$\operatorname{Hom}(G_n, K) = \prod_{2i \le n} \operatorname{Hom}(T_{n-2i}, K)$ with the product
differential ([Avr98, proof of Proposition 3.3.5 (2)], for $\operatorname{Hom}(-, K)$).

## Main results

* `ChainComplex.Shamash.length_homSeqCohomology`: the length of the cohomology of
  $\operatorname{Hom}(G, K)$ in degree `n` is the sum of the lengths of the cohomology of
  $\operatorname{Hom}(T, K)$ in the degrees $j \le n$ with $j \equiv n \bmod 2$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 3.3.5.

## Tags

change of rings, hypersurface, resolution
-/

@[expose] public section

universe u v w

open Finset

namespace ChainComplex.Shamash

variable {R : Type u} [CommRing R] {T : ℕ → Type v} [∀ j, AddCommGroup (T j)]
  [∀ j, Module R (T j)] (del : ∀ j, T (j + 1) →ₗ[R] T j) (sig : ∀ j, T j →ₗ[R] T (j + 1))

variable (R T) in
/-- The projection of $\prod_j T_j$ onto the term $G_n$ of the complex: the components $j \le n$
with $j \equiv n \bmod 2$ are kept. -/
def project (n : ℕ) : (∀ i, T i) →ₗ[R] grade R T n :=
  (LinearMap.pi fun j ↦ if j ≤ n ∧ (n + j) % 2 = 0 then LinearMap.proj j else 0).codRestrict
    (grade R T n) fun g ↦ mem_grade.mpr fun j hj ↦ by simp [hj]

/-- The projection of $\prod_jT_j$ onto $G_n$ keeps the component `j` of a family if $j\le n$ and
$j\equiv n\bmod2$. -/
theorem project_apply_of {n j : ℕ} (h : j ≤ n ∧ (n + j) % 2 = 0) (g : ∀ i, T i) :
    (project R T n g : ∀ i, T i) j = g j := by
  rw [project, LinearMap.codRestrict_apply, LinearMap.pi_apply, ite_eq_left h, LinearMap.proj_apply]

/-- The projection of $\prod_jT_j$ onto $G_n$ replaces the component `j` of a family by zero unless
$j\le n$ and $j\equiv n\bmod2$. -/
theorem project_apply_of_not {n j : ℕ} (h : ¬(j ≤ n ∧ (n + j) % 2 = 0)) (g : ∀ i, T i) :
    (project R T n g : ∀ i, T i) j = 0 := by
  rw [project, LinearMap.codRestrict_apply, LinearMap.pi_apply, ite_eq_right h,
    LinearMap.zero_apply]

variable (R T) in
/-- The inclusion of $T_j$ as the component `j` of $G_n$ (zero unless $j \le n$ and
$j \equiv n \bmod 2$). -/
def incl [DecidableEq ℕ] (n j : ℕ) : T j →ₗ[R] grade R T n :=
  project R T n ∘ₗ LinearMap.single R T j

/-- For $j\le n$ with $j\equiv n\bmod2$, the component `j` of the image of $x\in T_j$ in $G_n$ is
`x`. -/
theorem incl_apply_same [DecidableEq ℕ] {n j : ℕ} (h : j ≤ n ∧ (n + j) % 2 = 0) (x : T j) :
    (incl R T n j x : ∀ i, T i) j = x := by
  rw [incl, LinearMap.comp_apply, project_apply_of h]
  simp

/-- For $i≠j$, the component `i` of the image of $x\in T_j$ in $G_n$ is zero. -/
theorem incl_apply_of_ne [DecidableEq ℕ] {n j i : ℕ} (h : i ≠ j) (x : T j) :
    (incl R T n j x : ∀ i, T i) i = 0 := by
  by_cases hi : i ≤ n ∧ (n + i) % 2 = 0
  · rw [incl, LinearMap.comp_apply, project_apply_of hi]
    simp [h]
  · exact project_apply_of_not hi _

/-- The map $T_j\to G_n$ is zero unless $j\le n$ and $j\equiv n\bmod2$. -/
theorem incl_eq_zero [DecidableEq ℕ] {n j : ℕ} (h : ¬(j ≤ n ∧ (n + j) % 2 = 0)) :
    incl R T n j = 0 := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun i ↦ ?_)
  by_cases hi : i = j
  · subst hi
    exact project_apply_of_not h _
  · exact incl_apply_of_ne hi x

/-- An element of $G_n$ is the sum of its components. -/
theorem sum_incl [DecidableEq ℕ] (n : ℕ) (h : grade R T n) :
    ∑ i ∈ range (n + 1), incl R T n i ((h : ∀ i, T i) i) = h := by
  refine Subtype.ext (funext fun j ↦ ?_)
  rw [Submodule.coe_sum, Finset.sum_apply]
  by_cases hj : j ≤ n ∧ (n + j) % 2 = 0
  · rw [Finset.sum_eq_single j (fun i _ hi ↦ incl_apply_of_ne (Ne.symm hi) _)
      (fun hj' ↦ absurd (mem_range.mpr (by lia)) hj'), incl_apply_same hj]
  · rw [mem_grade.1 h.2 j hj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : j = i
    · subst hi
      rw [incl_eq_zero hj, LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    · exact incl_apply_of_ne hi _

variable {K : Type w} [AddCommGroup K] [Module R K] {del sig}

/-- If every linear map to `K` vanishes on the image of $\sigma$, a linear map
$\varphi \colon G_n \to K$ composed with the differential only sees $\partial$. -/
theorem apply_d_eq_sum_apply_incl [DecidableEq ℕ]
    (hσ : ∀ (j : ℕ) (α : T (j + 1) →ₗ[R] K), α ∘ₗ sig j = 0) (n : ℕ)
    (φ : grade R T n →ₗ[R] K) (g : grade R T (n + 1)) :
    φ (d del sig n g) =
      ∑ i ∈ range (n + 1), φ (incl R T n i (del i ((g : ∀ i, T i) (i + 1)))) := by
  conv_lhs => rw [← sum_incl n (d del sig n g), map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coe_d_apply, truncate_apply_of_le (by simpa [Nat.lt_succ_iff] using hi), totalD_apply,
    map_add, map_add, add_eq_left]
  rcases i with _ | k
  · rw [sigmaPart_zero, LinearMap.zero_apply, map_zero, map_zero]
  · rw [sigmaPart_succ_apply]
    exact LinearMap.congr_fun (hσ k (φ ∘ₗ incl R T n (k + 1))) ((g : ∀ i, T i) k)

/-- Suppose that every linear map $T_{j+1}\to K$ vanishes on the image of $\sigma$. Then every
linear map $\varphi\colon G_n\to K$ vanishes on the differentials of the elements of the component
$T_0$ of $G_{n+1}$. -/
theorem apply_d_incl_zero [DecidableEq ℕ]
    (hσ : ∀ (j : ℕ) (α : T (j + 1) →ₗ[R] K), α ∘ₗ sig j = 0) (n : ℕ)
    (φ : grade R T n →ₗ[R] K) (x : T 0) : φ (d del sig n (incl R T (n + 1) 0 x)) = 0 := by
  rw [apply_d_eq_sum_apply_incl hσ]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [incl_apply_of_ne (Nat.succ_ne_zero i), map_zero, map_zero, map_zero]

/-- Suppose that every linear map $T_{j+1}\to K$ vanishes on the image of $\sigma$. For a linear map
$\varphi\colon G_n\to K$ and `x` in the component $T_{k+1}$ of $G_{n+1}$, the value of $\varphi$ at
the differential of `x` is its value at $\partial(x)$ in the component $T_k$ of $G_n$. -/
theorem apply_d_incl_succ [DecidableEq ℕ]
    (hσ : ∀ (j : ℕ) (α : T (j + 1) →ₗ[R] K), α ∘ₗ sig j = 0) (n : ℕ)
    (φ : grade R T n →ₗ[R] K) (k : ℕ) (x : T (k + 1)) :
    φ (d del sig n (incl R T (n + 1) (k + 1) x)) = φ (incl R T n k (del k x)) := by
  by_cases hk : k ≤ n ∧ (n + k) % 2 = 0
  · rw [apply_d_eq_sum_apply_incl hσ, Finset.sum_eq_single k
      (fun i _ hi ↦ by rw [incl_apply_of_ne (by lia), map_zero, map_zero, map_zero])
      (fun hk' ↦ absurd (mem_range.mpr (by lia)) hk'), incl_apply_same (by lia)]
  · rw [incl_eq_zero (n := n + 1) (j := k + 1) (by lia), incl_eq_zero hk]
    simp

variable (R T K) in
/-- The components $\varphi|_{T_j}$, $j \le n$, of a linear map $\varphi \colon G_n \to K$. -/
def components [DecidableEq ℕ] (n : ℕ) :
    (grade R T n →ₗ[R] K) →ₗ[R] (∀ j : Fin (n + 1), T j →ₗ[R] K) :=
  LinearMap.pi fun j ↦ LinearMap.lcomp R K (incl R T n j)

/-- The component $j$ of $\varphi$ is $\varphi$ composed with the inclusion of $T_j$. -/
theorem components_apply [DecidableEq ℕ] (n : ℕ) (φ : grade R T n →ₗ[R] K) (j : Fin (n + 1)) :
    components R T K n φ j = φ ∘ₗ incl R T n j := rfl

/-- A linear map on $G_n$ is determined by its components. -/
theorem components_injective [DecidableEq ℕ] (n : ℕ) :
    Function.Injective (components R T K n) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  refine LinearMap.ext fun g ↦ ?_
  rw [← sum_incl n g, map_sum]
  exact Finset.sum_eq_zero fun i hi ↦
    LinearMap.congr_fun (congrFun hφ ⟨i, mem_range.mp hi⟩) _

variable (R T) in
/-- The linear map $G_n \to K$ with given components. -/
def ofComponents (n : ℕ) (α : ∀ j : Fin (n + 1), T j →ₗ[R] K) : grade R T n →ₗ[R] K :=
  ∑ j : Fin (n + 1), α j ∘ₗ LinearMap.proj (j : ℕ) ∘ₗ (grade R T n).subtype

private theorem ofComponents_apply (n : ℕ) (α : ∀ j : Fin (n + 1), T j →ₗ[R] K) (g : grade R T n) :
    ofComponents R T n α g = ∑ j : Fin (n + 1), α j ((g : ∀ i, T i) j) :=
  LinearMap.sum_apply _ _ _

/-- Let $\alpha_j\colon T_j\to K$, $j\le n$, be linear maps with $\alpha_j=0$ unless
$j\equiv n\bmod2$. The linear map $G_n\to K$ with components $\alpha_j$ restricts to $\alpha_i$ on
each $T_i$. -/
theorem ofComponents_incl [DecidableEq ℕ] (n : ℕ) (α : ∀ j : Fin (n + 1), T j →ₗ[R] K)
    (hα : ∀ j : Fin (n + 1), (n + j) % 2 ≠ 0 → α j = 0) (i : Fin (n + 1)) (x : T i) :
    ofComponents R T n α (incl R T n i x) = α i x := by
  rw [ofComponents_apply]
  by_cases hi : (n + i) % 2 = 0
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [incl_apply_of_ne (fun h ↦ hj (Fin.ext h)), map_zero]) (fun h ↦ absurd (mem_univ i) h),
      incl_apply_same ⟨Nat.lt_succ_iff.mp i.2, hi⟩]
  · rw [incl_eq_zero (fun h ↦ hi h.2), hα i hi]
    simp

section

variable [DecidableEq ℕ] (hσ : ∀ (j : ℕ) (α : T (j + 1) →ₗ[R] K), α ∘ₗ sig j = 0)

include hσ in
/-- The cocycles of $\operatorname{Hom}(G, K)$ are the maps whose components are cocycles of
$\operatorname{Hom}(T, K)$. -/
theorem map_components_ker_homD (n : ℕ) :
    (LinearMap.ker (Module.homSeqD (fun n ↦ grade R T n) (d del sig) K n)).map
        (components R T K n) =
      Submodule.pi Set.univ fun j : Fin (n + 1) ↦
        if (n + j) % 2 = 0 then LinearMap.ker (Module.homSeqD T del K j) else ⊥ := by
  ext α
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_pi, Set.mem_univ,
    forall_true_left]
  constructor
  · rintro ⟨φ, hφ, rfl⟩ j
    split_ifs with hj
    · refine LinearMap.mem_ker.mpr (LinearMap.ext fun x ↦ ?_)
      rw [Module.homSeqD_apply] at hφ ⊢
      rw [components_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← apply_d_incl_succ hσ]
      exact LinearMap.congr_fun hφ _
    · refine (Submodule.mem_bot R).mpr (LinearMap.ext fun x ↦ ?_)
      rw [components_apply, LinearMap.comp_apply, incl_eq_zero (fun h ↦ hj h.2)]
      simp
  · intro hα
    have hα0 : ∀ j : Fin (n + 1), (n + j) % 2 ≠ 0 → α j = 0 := fun j hj ↦ by
      have := hα j
      rwa [ite_eq_right hj, Submodule.mem_bot] at this
    refine ⟨ofComponents R T n α, LinearMap.ext fun g ↦ ?_, funext fun i ↦
      LinearMap.ext fun x ↦ ofComponents_incl n α hα0 i x⟩
    rw [Module.homSeqD_apply, LinearMap.comp_apply, apply_d_eq_sum_apply_incl hσ]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [ofComponents_incl n α hα0 ⟨i, mem_range.mp hi⟩]
    have := hα ⟨i, mem_range.mp hi⟩
    split_ifs at this with h
    · rw [LinearMap.mem_ker, Module.homSeqD_apply] at this
      exact LinearMap.congr_fun this _
    · rw [(Submodule.mem_bot R).mp this, LinearMap.zero_apply]

/-- In degree zero, the coboundaries of $\operatorname{Hom}(G, K)$ are the maps whose components
are coboundaries of $\operatorname{Hom}(T, K)$: both are zero. -/
theorem map_components_homCoboundaries_zero :
    (Module.homSeqCoboundaries (fun n ↦ grade R T n) (d del sig) K 0).map (components R T K 0) =
      Submodule.pi Set.univ fun j : Fin (0 + 1) ↦
        if (0 + (j : ℕ)) % 2 = 0 then Module.homSeqCoboundaries T del K j else ⊥ := by
  ext α
  simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨φ, hφ, rfl⟩ j
    rw [Module.homSeqCoboundaries_zero, Submodule.mem_bot] at hφ
    rw [hφ, map_zero]
    exact Submodule.zero_mem _
  · intro hα
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    funext j
    have := hα j
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := by lia
    rw [Module.homSeqCoboundaries_zero, ite_self, Submodule.mem_bot] at this
    exact this.symm

include hσ in
/-- The components of a coboundary of $\operatorname{Hom}(G, K)$ of degree `m + 1` are
coboundaries of $\operatorname{Hom}(T, K)$ in the degrees of the parity of `m + 1`, and zero in
the other degrees. -/
theorem components_homSeqD_mem (m : ℕ) (ψ : grade R T m →ₗ[R] K) (j : Fin (m + 1 + 1)) :
    components R T K (m + 1) (Module.homSeqD (fun n ↦ grade R T n) (d del sig) K m ψ) j ∈
      if (m + 1 + j) % 2 = 0 then Module.homSeqCoboundaries T del K j else ⊥ := by
  obtain ⟨j, hj⟩ := j
  split_ifs with hpar
  · rcases j with _ | k
    · rw [Module.homSeqCoboundaries_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x ↦ ?_
      rw [components_apply, Module.homSeqD_apply]
      exact apply_d_incl_zero hσ m ψ x
    · rw [Module.homSeqCoboundaries_succ]
      refine ⟨ψ ∘ₗ incl R T m k, LinearMap.ext fun x ↦ ?_⟩
      rw [components_apply, Module.homSeqD_apply, Module.homSeqD_apply]
      exact (apply_d_incl_succ hσ m ψ k x).symm
  · refine (Submodule.mem_bot R).mpr (LinearMap.ext fun x ↦ ?_)
    rw [components_apply, LinearMap.comp_apply, incl_eq_zero (fun h ↦ hpar h.2)]
    simp

/-- A family of coboundaries of $\operatorname{Hom}(T, K)$ in the degrees $j + 1 \le m + 1$ of the
parity of `m + 1`, and of zeros in the other degrees, lifts to a family of cochains of degrees
$j \le m$ vanishing in the degrees of the parity of `m + 1`. -/
theorem exists_homSeqD_eq_of_mem (m : ℕ) (α : ∀ j : Fin (m + 1 + 1), T j →ₗ[R] K)
    (hα : ∀ j : Fin (m + 1 + 1),
      α j ∈ if (m + 1 + j) % 2 = 0 then Module.homSeqCoboundaries T del K j else ⊥) :
    ∃ β : ∀ j : Fin (m + 1), T j →ₗ[R] K, (∀ j : Fin (m + 1), (m + j) % 2 ≠ 0 → β j = 0) ∧
      ∀ j : Fin (m + 1), Module.homSeqD T del K j (β j) = α ⟨j + 1, by lia⟩ := by
  have hex : ∀ i : Fin (m + 1), ∃ b : T i →ₗ[R] K, ((m + i) % 2 ≠ 0 → b = 0) ∧
      Module.homSeqD T del K i b = α ⟨i + 1, by lia⟩ := fun i ↦ by
    have := hα ⟨i + 1, by lia⟩
    by_cases hi : (m + i) % 2 = 0
    · rw [ite_eq_left (by simpa using (by lia : (m + 1 + (i + 1)) % 2 = 0)),
        Module.homSeqCoboundaries_succ] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, fun h ↦ absurd hi h, hb⟩
    · rw [ite_eq_right (by simpa using (by lia : ¬(m + 1 + (i + 1)) % 2 = 0)),
        Submodule.mem_bot] at this
      exact ⟨0, fun _ ↦ rfl, by rw [map_zero, this]⟩
  choose β hβ0 hβ using hex
  exact ⟨β, hβ0, hβ⟩

include hσ in
/-- A family of coboundaries of $\operatorname{Hom}(T, K)$ in the degrees of the parity of
`m + 1`, and of zeros in the other degrees, is the family of components of a coboundary of
$\operatorname{Hom}(G, K)$ of degree `m + 1`. -/
theorem exists_components_homSeqD_eq (m : ℕ) (α : ∀ j : Fin (m + 1 + 1), T j →ₗ[R] K)
    (hα : ∀ j : Fin (m + 1 + 1),
      α j ∈ if (m + 1 + j) % 2 = 0 then Module.homSeqCoboundaries T del K j else ⊥) :
    ∃ ψ : grade R T m →ₗ[R] K,
      components R T K (m + 1) (Module.homSeqD (fun n ↦ grade R T n) (d del sig) K m ψ) = α := by
  obtain ⟨β, hβ0, hβ⟩ := exists_homSeqD_eq_of_mem m α hα
  refine ⟨ofComponents R T m β, funext fun j ↦ LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := j
  rw [components_apply, Module.homSeqD_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rcases j with _ | k
  · rw [apply_d_incl_zero hσ]
    have := hα ⟨0, hj⟩
    rw [Module.homSeqCoboundaries_zero, ite_self, Submodule.mem_bot] at this
    rw [this, LinearMap.zero_apply]
  · rw [apply_d_incl_succ hσ, ofComponents_incl m β hβ0 ⟨k, by lia⟩, ← hβ ⟨k, by lia⟩,
      Module.homSeqD_apply, LinearMap.comp_apply]

include hσ in
/-- The coboundaries of $\operatorname{Hom}(G, K)$ are the maps whose components are coboundaries
of $\operatorname{Hom}(T, K)$. -/
theorem map_components_homCoboundaries (n : ℕ) :
    (Module.homSeqCoboundaries (fun n ↦ grade R T n) (d del sig) K n).map (components R T K n) =
      Submodule.pi Set.univ fun j : Fin (n + 1) ↦
        if (n + j) % 2 = 0 then Module.homSeqCoboundaries T del K j else ⊥ := by
  rcases n with _ | m
  · exact map_components_homCoboundaries_zero
  · ext α
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    rw [Module.homSeqCoboundaries_succ]
    constructor
    · rintro ⟨φ, ⟨ψ, rfl⟩, rfl⟩ j
      exact components_homSeqD_mem hσ m ψ j
    · intro hα
      obtain ⟨ψ, hψ⟩ := exists_components_homSeqD_eq hσ m α hα
      exact ⟨_, ⟨ψ, rfl⟩, hψ⟩

include hσ in
/-- **The cohomology of $\operatorname{Hom}(G, K)$.**  If every linear map to `K` vanishes on the
image of $\sigma$, the differential of $\operatorname{Hom}(G, K)$ is the product of the
differentials of $\operatorname{Hom}(T, K)$; hence the length of its cohomology in degree `n` is
the sum over $j \le n$, $j \equiv n \bmod 2$, of the lengths of the cohomology of
$\operatorname{Hom}(T, K)$ in degree `j`. -/
theorem length_homSeqCohomology (n : ℕ) :
    Module.length R (Module.homSeqCohomology (fun n ↦ grade R T n) (d del sig) K n) =
      ∑ j ∈ range (n + 1), if (n + j) % 2 = 0 then
        Module.length R (Module.homSeqCohomology T del K j) else 0 := by
  rw [Module.length_subquotient_congr (components R T K n) (components_injective n)
      (map_components_ker_homD hσ n) (map_components_homCoboundaries hσ n),
    Module.length_pi_subquotient, ← Fin.sum_univ_eq_sum_range (fun j ↦ if (n + j) % 2 = 0 then
      Module.length R (Module.homSeqCohomology T del K j) else 0)]
  exact Finset.sum_congr rfl fun j _ ↦ Module.length_ite_subquotient _ _ _

end

section Augmentation

/-- The augmentation $G_0 \to K$ of the complex given by a linear map
$\varepsilon \colon T_0 \to K$, through the identification $G_0 = T_0$. -/
def augmentation (ε : T 0 →ₗ[R] K) : grade R T 0 →ₗ[R] K :=
  ε ∘ₗ LinearMap.proj 0 ∘ₗ (grade R T 0).subtype

/-- The augmentation $G_0\to K$ given by a linear map $\varepsilon\colon T_0\to K$ sends a family
`g` to $\varepsilon(g_0)$. -/
@[simp]
theorem augmentation_apply (ε : T 0 →ₗ[R] K) (g : grade R T 0) :
    augmentation ε g = ε ((g : ∀ i, T i) 0) := rfl

end Augmentation

end ChainComplex.Shamash
