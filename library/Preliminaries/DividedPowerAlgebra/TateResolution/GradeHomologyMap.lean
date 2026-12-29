/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedHomology
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDifferential
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.EvenPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddExtensionLeibniz
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddExtensionUnique

/-!
# Maps on the homology of differential graded algebras

Let $A$ and $B$ be differential graded algebras.  A linear map $g \colon A \to B$ that sends the
cycles of degree $n$ to cycles of degree $m$ and the boundaries of degree $n$ to boundaries
induces a map $H_n(A) \to H_m(B)$.  No compatibility with products or with the differentials in
other degrees is asked, so the construction covers multiplication by a cycle, coefficient maps
and connecting maps.

## Main definitions

* `DividedPowers.TateResolution.homogeneousCycles`,
  `DividedPowers.TateResolution.homogeneousBoundaries`: the cycles and the boundaries of a given
  degree, as submodules of the algebra.
* `DividedPowers.TateResolution.gradeCyclesMapOfLinearMap`: the map on cycles.
* `DividedPowers.TateResolution.gradeHomologyMap`: the map on homology.

## Main results

* `DividedPowers.TateResolution.gradeHomology_mk_eq_zero_iff`: the class of a cycle vanishes
  exactly when the cycle is the boundary of an element one degree up.
* `DividedPowers.TateResolution.map_subtype_gradeCycles`,
  `DividedPowers.TateResolution.map_subtype_gradeBoundaries`: the cycles and the boundaries of a
  given degree are the images of AxiomMath's `gradeCycles` and `gradeBoundaries`.
* `DividedPowers.TateResolution.gradedPart_mem_homogeneousCycles`,
  `DividedPowers.TateResolution.gradedPart_mem_homogeneousBoundaries`: the homogeneous components
  of a cycle are cycles, and those of a boundary are boundaries.

In the namespace `DividedPowers.TateResolution.IsDifferentialGradedAlgebra`:

* `differential_mul_eq_zero`, `exists_differential_eq_mul_differential`: the product of two
  cycles is a cycle, and the product of a cycle and a boundary is a boundary.
* `differential_sum_mul_eq_zero`, `exists_differential_eq_sum_mul_differential`: the same for
  combinations with cycles as coefficients.
* `mul_mem_ker`, `mul_mem_range`, `mul_mem_range_of_mem_range`: the product of two cycles is a
  cycle, and the product of a cycle and a boundary, in either order, is a boundary; the factors need
  not be homogeneous.

## Tags

differential graded algebra, homology
-/

@[expose] public section

namespace DividedPowers.TateResolution

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B]
  [Algebra R B] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 dA] (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (dB : B →ₗ[R] B)
  [IsDifferentialGradedAlgebra ℬ dB]

/-- A homogeneous element killed by the differential, as a cycle of its degree. -/
def gradeCycles.ofMem {n : ℕ} (x : A) (hx : x ∈ 𝒜 n) (hd : dA x = 0) : gradeCycles 𝒜 dA n :=
  ⟨⟨x, hx⟩, hd⟩

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The element of `A` underlying the cycle `gradeCycles.ofMem x` is `x`. -/
@[simp]
theorem gradeCycles.coe_ofMem {n : ℕ} (x : A) (hx : x ∈ 𝒜 n) (hd : dA x = 0) :
    ((gradeCycles.ofMem 𝒜 dA x hx hd : 𝒜 n) : A) = x :=
  rfl

variable {𝒜 dA} in
omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- A cycle of degree `n` is homogeneous of degree `n`. -/
theorem gradeCycles.coe_mem {n : ℕ} (x : gradeCycles 𝒜 dA n) : ((x : 𝒜 n) : A) ∈ 𝒜 n :=
  (x : 𝒜 n).property

variable {𝒜 dA} in
omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The differential kills a cycle. -/
@[simp]
theorem gradeCycles.differential_coe {n : ℕ} (x : gradeCycles 𝒜 dA n) :
    dA ((x : 𝒜 n) : A) = 0 :=
  x.property

variable {𝒜 dA} in
omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- Two cycles with the same underlying element are equal. -/
@[ext]
theorem gradeCycles.ext {n : ℕ} {x y : gradeCycles 𝒜 dA n}
    (h : ((x : 𝒜 n) : A) = ((y : 𝒜 n) : A)) : x = y :=
  Subtype.ext (Subtype.ext h)

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The class of a cycle vanishes exactly when the cycle is the boundary of an element one degree
up. -/
theorem gradeHomology_mk_eq_zero_iff {n : ℕ} (x : gradeCycles 𝒜 dA n) :
    (Submodule.Quotient.mk x : gradeHomology 𝒜 dA n) = 0 ↔
      ∃ y ∈ 𝒜 (n + 1), dA y = ((x : 𝒜 n) : A) :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_gradeBoundaries_iff 𝒜 dA)

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The classes of two cycles agree exactly when the cycles differ by the boundary of an element
one degree up. -/
theorem gradeHomology_mk_eq_mk_iff {n : ℕ} (x y : gradeCycles 𝒜 dA n) :
    (Submodule.Quotient.mk x : gradeHomology 𝒜 dA n) = Submodule.Quotient.mk y ↔
      ∃ w ∈ 𝒜 (n + 1), dA w = ((x : 𝒜 n) : A) - ((y : 𝒜 n) : A) := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, gradeHomology_mk_eq_zero_iff, Submodule.coe_sub,
    Submodule.coe_sub]

/-- The map on cycles induced by a linear map that sends the cycles of degree `n` to cycles of
degree `m`.  AxiomMath's `gradeCyclesMap` is the case of a map preserving the degrees and
commuting with the differentials. -/
def gradeCyclesMapOfLinearMap (g : A →ₗ[R] B) (n m : ℕ)
    (hg : ∀ x ∈ 𝒜 n, dA x = 0 → g x ∈ ℬ m) (hgd : ∀ x ∈ 𝒜 n, dA x = 0 → dB (g x) = 0) :
    gradeCycles 𝒜 dA n →ₗ[R] gradeCycles ℬ dB m :=
  LinearMap.codRestrict (gradeCycles ℬ dB m)
    (LinearMap.codRestrict (ℬ m) (g.comp ((𝒜 n).subtype.comp (gradeCycles 𝒜 dA n).subtype))
      fun x ↦ hg _ (gradeCycles.coe_mem x) (gradeCycles.differential_coe x))
    fun x ↦ hgd _ (gradeCycles.coe_mem x) (gradeCycles.differential_coe x)

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] [GradedAlgebra ℬ]
  [IsDifferentialGradedAlgebra ℬ dB] in
/-- The map on cycles induced by a linear map `g` sends a cycle `x` to `g x`. -/
@[simp]
theorem coe_gradeCyclesMapOfLinearMap (g : A →ₗ[R] B) (n m : ℕ)
    (hg : ∀ x ∈ 𝒜 n, dA x = 0 → g x ∈ ℬ m) (hgd : ∀ x ∈ 𝒜 n, dA x = 0 → dB (g x) = 0)
    (x : gradeCycles 𝒜 dA n) :
    ((gradeCyclesMapOfLinearMap 𝒜 dA ℬ dB g n m hg hgd x : ℬ m) : B) = g ((x : 𝒜 n) : A) :=
  rfl

/-- The map on homology induced by a linear map that sends the cycles of degree `n` to cycles of
degree `m` and the boundaries of degree `n` to boundaries. -/
def gradeHomologyMap (g : A →ₗ[R] B) (n m : ℕ)
    (hg : ∀ x ∈ 𝒜 n, dA x = 0 → g x ∈ ℬ m) (hgd : ∀ x ∈ 𝒜 n, dA x = 0 → dB (g x) = 0)
    (hb : ∀ y ∈ 𝒜 (n + 1), ∃ w ∈ ℬ (m + 1), dB w = g (dA y)) :
    gradeHomology 𝒜 dA n →ₗ[R] gradeHomology ℬ dB m :=
  Submodule.mapQ _ _ (gradeCyclesMapOfLinearMap 𝒜 dA ℬ dB g n m hg hgd) <| by
    intro x hx
    obtain ⟨y, hy, hdy⟩ := (mem_gradeBoundaries_iff 𝒜 dA).mp hx
    obtain ⟨w, hw, hdw⟩ := hb y hy
    exact (mem_gradeBoundaries_iff ℬ dB).mpr ⟨w, hw, hdw.trans (congrArg g hdy)⟩

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] [GradedAlgebra ℬ]
  [IsDifferentialGradedAlgebra ℬ dB] in
/-- The map on homology induced by a linear map `g` sends the class of a cycle `x` to the class of
`g x`. -/
@[simp]
theorem gradeHomologyMap_mk (g : A →ₗ[R] B) (n m : ℕ)
    (hg : ∀ x ∈ 𝒜 n, dA x = 0 → g x ∈ ℬ m) (hgd : ∀ x ∈ 𝒜 n, dA x = 0 → dB (g x) = 0)
    (hb : ∀ y ∈ 𝒜 (n + 1), ∃ w ∈ ℬ (m + 1), dB w = g (dA y)) (x : gradeCycles 𝒜 dA n) :
    gradeHomologyMap 𝒜 dA ℬ dB g n m hg hgd hb (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (gradeCyclesMapOfLinearMap 𝒜 dA ℬ dB g n m hg hgd x) :=
  rfl

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] [GradedAlgebra ℬ]
  [IsDifferentialGradedAlgebra ℬ dB] in
/-- The induced map sends the class of a cycle `x` to the class of any cycle whose underlying
element is the image of `x`. -/
theorem gradeHomologyMap_mk_eq (g : A →ₗ[R] B) (n m : ℕ)
    (hg : ∀ x ∈ 𝒜 n, dA x = 0 → g x ∈ ℬ m) (hgd : ∀ x ∈ 𝒜 n, dA x = 0 → dB (g x) = 0)
    (hb : ∀ y ∈ 𝒜 (n + 1), ∃ w ∈ ℬ (m + 1), dB w = g (dA y)) (x : gradeCycles 𝒜 dA n)
    (y : gradeCycles ℬ dB m) (hy : ((y : ℬ m) : B) = g ((x : 𝒜 n) : A)) :
    gradeHomologyMap 𝒜 dA ℬ dB g n m hg hgd hb (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk y := by
  rw [gradeHomologyMap_mk]
  exact congrArg _ (gradeCycles.ext hy.symm)

section Products

variable {𝒜 dA}

/-- The product of two homogeneous cycles is a cycle. -/
theorem IsDifferentialGradedAlgebra.differential_mul_eq_zero {i j : ℕ} {x y : A} (hx : x ∈ 𝒜 i)
    (hdx : dA x = 0) (hy : y ∈ 𝒜 j) (hdy : dA y = 0) : dA (x * y) = 0 := by
  rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := dA) hx hy, hdx, hdy, zero_mul, mul_zero,
    smul_zero, add_zero]

/-- The product of a cycle $z$ of degree $d$ with a boundary $\partial e$, where $e$ has
degree $k$, is the boundary of an element of degree $d + k$. -/
theorem IsDifferentialGradedAlgebra.exists_differential_eq_mul_differential {d k : ℕ} {z e : A}
    (hz : z ∈ 𝒜 d) (hdz : dA z = 0) (he : e ∈ 𝒜 k) : ∃ c ∈ 𝒜 (d + k), dA c = z * dA e := by
  refine ⟨(-1 : R) ^ d • (z * e), Submodule.smul_mem _ _ (SetLike.mul_mem_graded hz he), ?_⟩
  rw [map_smul, IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := dA) hz he, hdz, zero_mul,
    zero_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- A combination $\sum_i z_i \partial e_i$ of boundaries with cycles $z_i$ of degree $d$ as
coefficients, where the $e_i$ have degree $k$, is the boundary of an element of degree
$d + k$. -/
theorem IsDifferentialGradedAlgebra.exists_differential_eq_sum_mul_differential {d k : ℕ}
    {ι : Type*} (s : Finset ι) {z e : ι → A} (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0)
    (he : ∀ i, e i ∈ 𝒜 k) : ∃ c ∈ 𝒜 (d + k), dA c = ∑ i ∈ s, z i * dA (e i) := by
  choose c hc hdc using fun i ↦
    IsDifferentialGradedAlgebra.exists_differential_eq_mul_differential (hz i) (hdz i) (he i)
  exact ⟨∑ i ∈ s, c i, Submodule.sum_mem _ fun i _ ↦ hc i, by simp [hdc]⟩

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- A combination $\sum_i z_i a_i$ of elements of degree $n$ with coefficients of degree $d$ has
degree $d + n$. -/
theorem sum_mul_mem_grade {d n : ℕ} {ι : Type*} (s : Finset ι) {z a : ι → A} (hz : ∀ i, z i ∈ 𝒜 d)
    (ha : ∀ i, a i ∈ 𝒜 n) : ∑ i ∈ s, z i * a i ∈ 𝒜 (d + n) :=
  Submodule.sum_mem _ fun i _ ↦ SetLike.mul_mem_graded (hz i) (ha i)

/-- A combination $\sum_i z_i a_i$ of cycles of degree $n$ with cycles of degree $d$ as
coefficients is a cycle. -/
theorem IsDifferentialGradedAlgebra.differential_sum_mul_eq_zero {d n : ℕ} {ι : Type*}
    (s : Finset ι) {z a : ι → A} (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0)
    (ha : ∀ i, a i ∈ 𝒜 n) (hda : ∀ i, dA (a i) = 0) : dA (∑ i ∈ s, z i * a i) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ ↦
    IsDifferentialGradedAlgebra.differential_mul_eq_zero (hz i) (hdz i) (ha i) (hda i)

variable (𝒜) in
include 𝒜 in
/-- The product of two cycles, homogeneous or not, is a cycle.  Rests on AxiomMath's
`differential_mul_sign`. -/
theorem IsDifferentialGradedAlgebra.mul_mem_ker {a b : A} (ha : a ∈ LinearMap.ker dA)
    (hb : b ∈ LinearMap.ker dA) : a * b ∈ LinearMap.ker dA := by
  rw [LinearMap.mem_ker, differential_mul_sign 𝒜 dA, LinearMap.mem_ker.1 ha,
    LinearMap.mem_ker.1 hb, zero_mul, mul_zero, add_zero]

variable (𝒜) in
include 𝒜 in
/-- The product of a boundary and a cycle, homogeneous or not, is a boundary.  Rests on AxiomMath's
`differential_mul_sign`. -/
theorem IsDifferentialGradedAlgebra.mul_mem_range_of_mem_range {x y : A}
    (hx : x ∈ LinearMap.range dA) (hy : dA y = 0) : x * y ∈ LinearMap.range dA := by
  obtain ⟨w, rfl⟩ := hx
  exact ⟨w * y, by rw [differential_mul_sign 𝒜 dA, hy, mul_zero, add_zero]⟩

variable (𝒜) in
include 𝒜 in
/-- The product of a cycle and a boundary, homogeneous or not, is a boundary.  Rests on AxiomMath's
`differential_mul_signRingHom` and `differential_signRingHom`. -/
theorem IsDifferentialGradedAlgebra.mul_mem_range {x y : A} (hx : dA x = 0)
    (hy : y ∈ LinearMap.range dA) : x * y ∈ LinearMap.range dA := by
  obtain ⟨w, rfl⟩ := hy
  refine ⟨signRingHom 𝒜 1 x * w, ?_⟩
  rw [differential_mul_signRingHom 𝒜, differential_signRingHom 𝒜, hx, map_zero, neg_zero, zero_mul,
    zero_add, signRingHom_signRingHom]

end Products

section Submodules

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA]

/-- The cycles of degree `m` of a graded algebra with a differential, as a submodule of the
algebra: the elements of degree `m` killed by the differential. -/
def homogeneousCycles (m : ℕ) : Submodule R A :=
  𝒜 m ⊓ LinearMap.ker dA

/-- The boundaries of degree `m` of a graded algebra with a differential, as a submodule of the
algebra: the differentials of the elements of degree `m + 1`. -/
def homogeneousBoundaries (m : ℕ) : Submodule R A :=
  (𝒜 (m + 1)).map dA

variable {𝒜 dA}

/-- An element is a cycle of degree `m` if and only if it is homogeneous of degree `m` and its
differential vanishes. -/
theorem mem_homogeneousCycles_iff {m : ℕ} {x : A} :
    x ∈ homogeneousCycles 𝒜 dA m ↔ x ∈ 𝒜 m ∧ dA x = 0 :=
  Iff.rfl

/-- An element is a boundary of degree `m` if and only if it is the differential of an element
of degree `m + 1`. -/
theorem mem_homogeneousBoundaries_iff {m : ℕ} {x : A} :
    x ∈ homogeneousBoundaries 𝒜 dA m ↔ ∃ b ∈ 𝒜 (m + 1), dA b = x :=
  Iff.rfl

variable (𝒜 dA)

/-- The cycles of degree `m` are the image in the algebra of AxiomMath's `gradeCycles`. -/
theorem map_subtype_gradeCycles (m : ℕ) :
    (gradeCycles 𝒜 dA m).map (𝒜 m).subtype = homogeneousCycles 𝒜 dA m := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨y.2, hy⟩

variable [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA]

/-- The boundaries of degree `m` are the image in the algebra of AxiomMath's
`gradeBoundaries`. -/
theorem map_subtype_gradeBoundaries (m : ℕ) :
    (gradeBoundaries 𝒜 dA m).map (𝒜 m).subtype = homogeneousBoundaries 𝒜 dA m := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact mem_homogeneousBoundaries_iff.2 ((mem_gradeBoundaries_iff 𝒜 dA).1 hy)
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨dA b, IsDifferentialGradedAlgebra.d_mem hb⟩,
      (mem_gradeBoundaries_iff 𝒜 dA).2 ⟨b, hb, rfl⟩, rfl⟩

end Submodules

/-! ### Homogeneous components of cycles and boundaries -/

section Components

variable {𝒜 dA}

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- An element all of whose homogeneous components lie in a submodule lies in the submodule. -/
theorem mem_of_forall_gradedPart_mem {N : Submodule R A} {x : A}
    (h : ∀ m, gradedPart 𝒜 x m ∈ N) : x ∈ N := by
  obtain ⟨s, hs⟩ := exists_gradedPart_decomposition 𝒜 x
  rw [hs]
  exact sum_mem fun m _ ↦ h m

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- For $z$ of degree $d$, the component of degree $d + n$ of $zx$ is $z$ times the component of
degree $n$ of $x$. -/
theorem gradedPart_mul_of_left_mem {d : ℕ} {z : A} (hz : z ∈ 𝒜 d) (x : A) (n : ℕ) :
    gradedPart 𝒜 (z * x) (d + n) = z * gradedPart 𝒜 x n :=
  DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hz

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- For $z$ of degree $d$, the components of $zx$ of the degrees below $d$ vanish. -/
theorem gradedPart_mul_of_left_mem_of_lt {d m : ℕ} {z : A} (hz : z ∈ 𝒜 d) (x : A) (hm : m < d) :
    gradedPart 𝒜 (z * x) m = 0 :=
  DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 hz hm.not_ge

/-- The component of degree $m$ of $\partial x$ is the differential of the component of degree
$m + 1$ of $x$. -/
theorem gradedPart_differential (x : A) (m : ℕ) :
    gradedPart 𝒜 (dA x) m = dA (gradedPart 𝒜 x (m + 1)) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [map_zero, gradedPart_zero]
  | add a b ha hb => simp only [map_add, gradedPart_add, ha, hb]
  | @homogeneous k a =>
    cases k with
    | zero =>
      rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) a.2, gradedPart_zero,
        gradedPart_of_mem_ne 𝒜 a.2 m.succ_ne_zero.symm, map_zero]
    | succ k =>
      have hda := IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := dA) a.2
      rcases eq_or_ne k m with rfl | hkm
      · rw [gradedPart_of_mem_same 𝒜 hda, gradedPart_of_mem_same 𝒜 a.2]
      · rw [gradedPart_of_mem_ne 𝒜 hda hkm, gradedPart_of_mem_ne 𝒜 a.2 (by lia), map_zero]

/-- The homogeneous components of a cycle are cycles. -/
theorem gradedPart_mem_homogeneousCycles {x : A} (hx : x ∈ LinearMap.ker dA) (m : ℕ) :
    gradedPart 𝒜 x m ∈ homogeneousCycles 𝒜 dA m := by
  refine mem_homogeneousCycles_iff.2 ⟨gradedPart_mem 𝒜 x m, ?_⟩
  cases m with
  | zero => exact IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (gradedPart_mem 𝒜 x 0)
  | succ m => rw [← gradedPart_differential, LinearMap.mem_ker.1 hx, gradedPart_zero]

/-- The homogeneous components of a boundary are boundaries. -/
theorem gradedPart_mem_homogeneousBoundaries {x : A} (hx : x ∈ LinearMap.range dA) (m : ℕ) :
    gradedPart 𝒜 x m ∈ homogeneousBoundaries 𝒜 dA m := by
  obtain ⟨y, rfl⟩ := hx
  exact mem_homogeneousBoundaries_iff.2
    ⟨_, gradedPart_mem 𝒜 y (m + 1), (gradedPart_differential y m).symm⟩

/-- A homogeneous element of degree $m$ that is a boundary is the differential of an element of
degree $m + 1$. -/
theorem mem_homogeneousBoundaries_of_mem_range {m : ℕ} {x : A} (hx : x ∈ 𝒜 m)
    (h : x ∈ LinearMap.range dA) : x ∈ homogeneousBoundaries 𝒜 dA m := by
  rw [← gradedPart_of_mem_same 𝒜 hx]
  exact gradedPart_mem_homogeneousBoundaries h m

end Components

end DividedPowers.TateResolution
