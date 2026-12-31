/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Abel

/-!
# The complex of a square-zero homotopy

Let $(T, \partial)$ be a complex of $R$-modules in degrees $j \ge 0$ with maps $\sigma \colon T_j
\to T_{j+1}$ such that $\sigma^2 = 0$ and $\partial\sigma + \sigma\partial = 0$.  The complex $G$
has terms $G_n = \bigoplus_{2i \le n} x^{(i)} T_{n-2i}$ and differential $\partial(x^{(i)} u) =
x^{(i-1)} \sigma(u) + x^{(i)} \partial(u)$.  For $T = R \otimes_Q U$ with $R = Q/(f)$, $U$ a complex
of $Q$-modules and $\sigma$ a homotopy between $f$ and $0$ with $\sigma^2 = 0$, this is a resolution
over $R$ if $U$ is one over $Q$ (Shamash; `DifferentialGraded.LeftModule.shamash_exact`,
[Avr98, Example 3.1.2]).

## Main definitions

* `ChainComplex.Shamash.grade`, `ChainComplex.Shamash.d`: the terms and the differential of $G$.

## Main results

* `ChainComplex.Shamash.d_comp_d`: the differential squares to zero.

## Implementation notes

The term $G_n$ is the submodule of $\prod_j T_j$ of the families supported on the $j \le n$ with
$j \equiv n \bmod 2$; the component $j = n - 2i$ is the summand $x^{(i)} T_{n-2i}$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §3.1.

## Tags

change of rings, hypersurface, resolution
-/

@[expose] public section

universe u v

namespace ChainComplex.Shamash

variable {R : Type u} [CommRing R] {T : ℕ → Type v} [∀ j, AddCommGroup (T j)]
  [∀ j, Module R (T j)] (del : ∀ j, T (j + 1) →ₗ[R] T j) (sig : ∀ j, T j →ₗ[R] T (j + 1))

/-- The contribution of `sig` to the component `j` of the total differential: zero for `j = 0`,
and `sig j` applied to the component `j` for the component `j + 1`. -/
def sigmaPart : ∀ j, (∀ i, T i) →ₗ[R] T j
  | 0 => 0
  | j + 1 => sig j ∘ₗ LinearMap.proj j

/-- The contribution of `sig` to the component `0` is zero. -/
@[simp]
theorem sigmaPart_zero : sigmaPart sig 0 = 0 := rfl

/-- The contribution of `sig` to the component `j + 1` is `sig j` of the component `j`. -/
@[simp]
theorem sigmaPart_succ_apply (j : ℕ) (g : ∀ i, T i) : sigmaPart sig (j + 1) g = sig j (g j) := rfl

/-- The total differential $\partial + \sigma$ on $\prod_j T_j$: its component `j` is
$\partial(g_{j+1}) + \sigma(g_{j-1})$. -/
def totalD : (∀ i, T i) →ₗ[R] (∀ i, T i) :=
  LinearMap.pi fun j ↦ del j ∘ₗ LinearMap.proj (j + 1) + sigmaPart sig j

/-- The component `j` of the total differential $\partial+\sigma$ on $\prod_jT_j$ is
$\partial(g_{j+1})$ plus the contribution of $\sigma$ to the component `j`. -/
theorem totalD_apply (g : ∀ i, T i) (j : ℕ) :
    totalD del sig g j = del j (g (j + 1)) + sigmaPart sig j g := rfl

/-- The component `0` of the total differential $\partial+\sigma$ of a family `g` is
$\partial(g_1)$. -/
@[simp]
theorem totalD_apply_zero (g : ∀ i, T i) : totalD del sig g 0 = del 0 (g 1) := by
  simp [totalD, sigmaPart]

/-- The component `j + 1` of the total differential $\partial+\sigma$ of a family `g` is
$\partial(g_{j+2})+\sigma(g_j)$. -/
@[simp]
theorem totalD_apply_succ (g : ∀ i, T i) (j : ℕ) :
    totalD del sig g (j + 1) = del (j + 1) (g (j + 2)) + sig j (g j) := by
  simp [totalD, sigmaPart]

variable {del sig}

/-- The total differential squares to zero. -/
theorem totalD_totalD (hdd : ∀ j, del j ∘ₗ del (j + 1) = 0) (hss : ∀ j, sig (j + 1) ∘ₗ sig j = 0)
    (h0 : del 0 ∘ₗ sig 0 = 0) (hds : ∀ j, del (j + 1) ∘ₗ sig (j + 1) + sig j ∘ₗ del j = 0)
    (g : ∀ i, T i) : totalD del sig (totalD del sig g) = 0 := by
  funext j
  have hdd' : ∀ j x, del j (del (j + 1) x) = 0 := fun j x ↦ LinearMap.congr_fun (hdd j) x
  have hss' : ∀ j x, sig (j + 1) (sig j x) = 0 := fun j x ↦ LinearMap.congr_fun (hss j) x
  have h0' : ∀ x, del 0 (sig 0 x) = 0 := fun x ↦ LinearMap.congr_fun h0 x
  have hds' : ∀ j x, del (j + 1) (sig (j + 1) x) + sig j (del j x) = 0 :=
    fun j x ↦ LinearMap.congr_fun (hds j) x
  rcases j with _ | _ | j
  · simp [totalD_apply_zero, totalD_apply_succ, hdd', h0']
  · simp [totalD_apply_zero, totalD_apply_succ, hdd', hds']
  · simp only [totalD_apply_succ, map_add, hdd', hss', Pi.zero_apply, zero_add, add_zero]
    exact hds' (j + 1) (g (j + 2))

variable (R T) in
/-- The projection of $\prod_j T_j$ onto the components $j \le n$. -/
def truncate (n : ℕ) : (∀ i, T i) →ₗ[R] (∀ i, T i) :=
  LinearMap.pi fun j ↦ if j ≤ n then LinearMap.proj j else 0

/-- The projection of $\prod_jT_j$ onto the components $j\le n$ keeps the component `j` of a family
if $j\le n$. -/
theorem truncate_apply_of_le {n j : ℕ} (h : j ≤ n) (g : ∀ i, T i) : truncate R T n g j = g j := by
  simp [truncate, h]

/-- The projection of $\prod_jT_j$ onto the components $j\le n$ replaces the component `j` of a
family by zero if $j>n$. -/
theorem truncate_apply_of_lt {n j : ℕ} (h : n < j) (g : ∀ i, T i) : truncate R T n g j = 0 := by
  simp [truncate, Nat.not_le.mpr h]

variable (del sig) in
/-- The total differential of an element of degree zero. -/
theorem totalD_single_zero (x : T 0) :
    totalD del sig (Pi.single 0 x) = Pi.single 1 (sig 0 x) := by
  funext i
  rcases i with _ | _ | i
  · rw [totalD_apply_zero, Pi.single_eq_of_ne (by lia), Pi.single_eq_of_ne (by lia), map_zero]
  · rw [totalD_apply_succ, Pi.single_eq_of_ne (by lia), Pi.single_eq_same, Pi.single_eq_same,
      map_zero]
    exact zero_add _
  · rw [totalD_apply_succ, Pi.single_eq_of_ne (by lia), Pi.single_eq_of_ne (by lia),
      Pi.single_eq_of_ne (by lia), map_zero, map_zero, add_zero]

variable (del sig) in
/-- The total differential of an element of positive degree. -/
theorem totalD_single_succ (j : ℕ) (x : T (j + 1)) :
    totalD del sig (Pi.single (j + 1) x) =
      Pi.single j (del j x) + Pi.single (j + 2) (sig (j + 1) x) := by
  funext i
  have h (i : ℕ) (hi : i ≠ j) : del i (Pi.single (M := T) (j + 1) x (i + 1)) = 0 := by
    rw [Pi.single_eq_of_ne (by lia), map_zero]
  rcases i with _ | i
  · rw [totalD_apply_zero, Pi.add_apply, Pi.single_eq_of_ne (i := j + 2) (by lia), add_zero]
    by_cases hj : j = 0
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [h 0 (Ne.symm hj), Pi.single_eq_of_ne (Ne.symm hj)]
  · rw [totalD_apply_succ, Pi.add_apply]
    congr 1
    · by_cases hj : i + 1 = j
      · subst hj
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [h (i + 1) hj, Pi.single_eq_of_ne hj]
    · by_cases hj : i = j + 1
      · subst hj
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (by lia), map_zero]

/-- The projection of $\prod_jT_j$ onto the components $j\le n$ fixes the families concentrated in
one component $j\le n$. -/
theorem truncate_single_of_le {n j : ℕ} (h : j ≤ n) (x : T j) :
    truncate R T n (Pi.single j x) = Pi.single j x := by
  funext i
  by_cases hi : i = j
  · subst hi
    exact truncate_apply_of_le h _
  · rcases le_or_gt i n with hn | hn
    · exact truncate_apply_of_le hn _
    · rw [truncate_apply_of_lt hn, Pi.single_eq_of_ne hi]

/-- The projection of $\prod_jT_j$ onto the components $j\le n$ kills the families concentrated in
one component $j>n$. -/
theorem truncate_single_of_lt {n j : ℕ} (h : n < j) (x : T j) :
    truncate R T n (Pi.single j x) = 0 := by
  funext i
  rcases le_or_gt i n with hn | hn
  · rw [truncate_apply_of_le hn, Pi.single_eq_of_ne (by lia), Pi.zero_apply]
  · exact truncate_apply_of_lt hn _

variable (R T) in
/-- The term of degree `n` of the complex: the families $(g_j)$ with $g_j = 0$ unless $j \le n$ and
$j \equiv n \bmod 2$, that is $\bigoplus_{2i \le n} T_{n - 2i}$. -/
def grade (n : ℕ) : Submodule R (∀ i, T i) where
  carrier := {g | ∀ j, ¬(j ≤ n ∧ (n + j) % 2 = 0) → g j = 0}
  add_mem' hg hg' j hj := by simp [hg j hj, hg' j hj]
  zero_mem' _ _ := rfl
  smul_mem' a g hg j hj := by simp [hg j hj]

/-- A family $(g_j)$ belongs to the term $G_n$ if and only if $g_j=0$ for every `j` that does not
satisfy $j\le n$ and $j\equiv n\bmod2$. -/
theorem mem_grade {n : ℕ} {g : ∀ i, T i} :
    g ∈ grade R T n ↔ ∀ j, ¬(j ≤ n ∧ (n + j) % 2 = 0) → g j = 0 := Iff.rfl

variable (del sig) in
/-- For `g` in $G_{n+1}$, the components $j\le n$ of $(\partial+\sigma)(g)$ form an element of
$G_n$. -/
theorem truncate_totalD_mem_grade {n : ℕ} {g : ∀ i, T i} (hg : g ∈ grade R T (n + 1)) :
    truncate R T n (totalD del sig g) ∈ grade R T n := by
  intro j hj
  rcases Nat.lt_or_ge n j with h | h
  · exact truncate_apply_of_lt h _
  · rw [truncate_apply_of_le h]
    rcases j with _ | j
    · rw [totalD_apply_zero, hg 1 (by lia), map_zero]
    · rw [totalD_apply_succ, hg (j + 2) (by lia), hg j (by lia), map_zero, map_zero, add_zero]

variable (del sig) in
/-- The differential $G_{n+1} \to G_n$: the total differential followed by the projection onto the
components $j \le n$, that is $x^{(i)} u \mapsto x^{(i-1)} \sigma(u) + x^{(i)} \partial(u)$. -/
def d (n : ℕ) : grade R T (n + 1) →ₗ[R] grade R T n :=
  ((truncate R T n ∘ₗ totalD del sig) ∘ₗ (grade R T (n + 1)).subtype).codRestrict (grade R T n)
    fun g ↦ truncate_totalD_mem_grade del sig g.2

/-- The differential $G_{n+1}\to G_n$ sends `g` to the components $j\le n$ of
$(\partial+\sigma)(g)$. -/
@[simp]
theorem coe_d_apply (n : ℕ) (g : grade R T (n + 1)) :
    (d del sig n g : ∀ i, T i) = truncate R T n (totalD del sig g) := rfl

/-- The differential of the complex squares to zero. -/
theorem d_comp_d (hdd : ∀ j, del j ∘ₗ del (j + 1) = 0) (hss : ∀ j, sig (j + 1) ∘ₗ sig j = 0)
    (h0 : del 0 ∘ₗ sig 0 = 0) (hds : ∀ j, del (j + 1) ∘ₗ sig (j + 1) + sig j ∘ₗ del j = 0)
    (n : ℕ) : d del sig n ∘ₗ d del sig (n + 1) = 0 := by
  refine LinearMap.ext fun g ↦ Subtype.ext (funext fun j ↦ ?_)
  rw [LinearMap.comp_apply, coe_d_apply, coe_d_apply]
  rcases Nat.lt_or_ge n j with h | h
  · exact truncate_apply_of_lt h _
  · rw [truncate_apply_of_le h]
    have key := congrFun (totalD_totalD hdd hss h0 hds (g : ∀ i, T i)) j
    rcases j with _ | j
    · rw [totalD_apply_zero] at key ⊢
      rw [truncate_apply_of_le (by lia)]
      exact key
    · rw [totalD_apply_succ] at key ⊢
      rw [truncate_apply_of_le (by lia), truncate_apply_of_le (by lia)]
      exact key

end ChainComplex.Shamash
