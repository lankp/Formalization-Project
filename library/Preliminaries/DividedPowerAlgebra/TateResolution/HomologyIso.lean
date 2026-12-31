/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.TateResolution.ChainColimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroGrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.DividedPowerTower
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradeHomologyMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.RegularCycleSequenceDefs
public import Preliminaries.DividedPowerAlgebra.TateResolution.HomogeneousComponent

/-!
# Quasi-isomorphisms of differential graded algebras over two base rings

Let $A$ be a differential graded algebra over $Q$ and $B$ one over $R$.  A ring homomorphism
$\theta : A \to B$ that preserves degrees and commutes with the differentials is a
quasi-isomorphism if $H(\theta) : H(A) \to H(B)$ is bijective.  This file defines the notion and
shows that along a quasi-isomorphism the classes of cycles $z_1, \dots, z_r$ of $A$ form a regular
sequence on $H(A)$, respectively generate $H(A)$, if and only if the classes of
$\theta(z_1), \dots, \theta(z_r)$ do so for $H(B)$.  This is used for [Avr98, Theorem 6.1.8] and
[Avr98, Corollary 6.1.9].

## Main definitions

* `DividedPowers.TateResolution.IsQuasiIso`: a ring homomorphism between differential graded
  algebras is a quasi-isomorphism.

## Main results

* `DividedPowers.TateResolution.IsQuasiIso.of_bijective`: a bijective homomorphism compatible
  with degrees and differentials is a quasi-isomorphism.
* `DividedPowers.TateResolution.IsQuasiIso.id`,
  `DividedPowers.TateResolution.IsQuasiIso.comp`: the identity is a quasi-isomorphism, and
  quasi-isomorphisms compose.
* `DividedPowers.TateResolution.IsQuasiIso.forall_exists_differential_eq_iff`: the homology
  of $A$ vanishes in a degree if and only if that of $B$ does.
* `DividedPowers.TateResolution.IsQuasiIso.isRegularCycleSequence_iff`,
  `DividedPowers.TateResolution.IsQuasiIso.isHomologyGeneratedFrom_iff`: regular sequences of
  classes, and families of classes generating the homology, correspond.

## Implementation notes

The property is stated on cycles and boundaries; $A$ and $B$ are algebras over different rings,
and no module structure of $B$ over $Q$ is used.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 6.1.2, Theorem 6.1.8 and
  Corollary 6.1.9.

## Tags

quasi-isomorphism, differential graded algebra, regular sequence
-/

@[expose] public section

namespace DividedPowers.TateResolution

/-- An injective ring homomorphism of graded algebras that preserves the degrees reflects them. -/
theorem mem_grade_iff_of_injective {Q R A B : Type*} [CommRing Q] [CommRing R] [Ring A]
    [Algebra Q A] [Ring B] [Algebra R B] (𝒜 : ℕ → Submodule Q A) [GradedAlgebra 𝒜]
    (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] {θ : A →+* B} (hθ : Function.Injective θ)
    (h : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) (n : ℕ) (a : A) : θ a ∈ ℬ n ↔ a ∈ 𝒜 n := by
  refine ⟨fun ha ↦ ?_, h n a⟩
  have e : gradedPart 𝒜 a n = a :=
    hθ ((gradedPart_ringHom 𝒜 ℬ θ h a n).symm.trans (gradedPart_of_mem_same ℬ ha))
  exact e ▸ gradedPart_mem 𝒜 a n

variable {Q R A B : Type*} [CommRing Q] [CommRing R] [Ring A]
  [Algebra Q A] [Ring B] [Algebra R B]

/-- A ring homomorphism $\theta : A \to B$ from a differential graded algebra over $Q$ to one
over $R$ is a quasi-isomorphism: it preserves degrees, commutes with the differentials, and
induces an injective and surjective map on homology in every degree.  The last two conditions are
stated on cycles and boundaries: a cycle whose image is a boundary is a boundary, and every cycle
of $B$ is the image of a cycle of $A$ up to a boundary. -/
structure IsQuasiIso (𝒜 : ℕ → Submodule Q A) (dA : A →ₗ[Q] A) (ℬ : ℕ → Submodule R B)
    (dB : B →ₗ[R] B) (θ : A →+* B) : Prop where
  /-- The homomorphism preserves degrees. -/
  map_mem_grade (n : ℕ) (a : A) (ha : a ∈ 𝒜 n) : θ a ∈ ℬ n
  /-- The homomorphism commutes with the differentials. -/
  map_differential (a : A) : θ (dA a) = dB (θ a)
  /-- A cycle of $A$ whose image is a boundary is a boundary. -/
  exists_differential_eq (n : ℕ) (a : A) (ha : a ∈ 𝒜 n) (hda : dA a = 0) (b : B)
    (hb : b ∈ ℬ (n + 1)) (hdb : dB b = θ a) : ∃ a' ∈ 𝒜 (n + 1), dA a' = a
  /-- Every cycle of $B$ differs by a boundary from the image of a cycle of $A$. -/
  exists_map_add_differential (n : ℕ) (b : B) (hb : b ∈ ℬ n) (hdb : dB b = 0) :
    ∃ a ∈ 𝒜 n, dA a = 0 ∧ ∃ b' ∈ ℬ (n + 1), dB b' = b - θ a

variable {𝒜 : ℕ → Submodule Q A} {dA : A →ₗ[Q] A} {ℬ : ℕ → Submodule R B} {dB : B →ₗ[R] B}
  {θ : A →+* B}

/-- A bijective ring homomorphism that preserves and reflects degrees and commutes with the
differentials is a quasi-isomorphism. -/
theorem IsQuasiIso.of_bijective (hθ : Function.Bijective θ)
    (hmem : ∀ (n : ℕ) (a : A), θ a ∈ ℬ n ↔ a ∈ 𝒜 n) (hd : ∀ a : A, θ (dA a) = dB (θ a)) :
    IsQuasiIso 𝒜 dA ℬ dB θ where
  map_mem_grade n a ha := (hmem n a).2 ha
  map_differential := hd
  exists_differential_eq n a _ _ b hb hdb := by
    obtain ⟨a', rfl⟩ := hθ.2 b
    exact ⟨a', (hmem _ a').1 hb, hθ.1 (by rw [hd, hdb])⟩
  exists_map_add_differential n b hb hdb := by
    obtain ⟨a, rfl⟩ := hθ.2 b
    exact ⟨a, (hmem n a).1 hb, hθ.1 (by rw [hd, hdb, map_zero]), 0, zero_mem _, by simp⟩

/-- The identity of a differential graded algebra is a quasi-isomorphism. -/
theorem IsQuasiIso.id (𝒜 : ℕ → Submodule Q A) (dA : A →ₗ[Q] A) :
    IsQuasiIso 𝒜 dA 𝒜 dA (RingHom.id A) :=
  IsQuasiIso.of_bijective Function.bijective_id (fun _ _ ↦ Iff.rfl) fun _ ↦ rfl

/-- The composite of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem IsQuasiIso.comp {P C : Type*} [CommRing P] [Ring C] [Algebra P C]
    {𝒞 : ℕ → Submodule P C} {dC : C →ₗ[P] C} {η : B →+* C}
    (hη : IsQuasiIso ℬ dB 𝒞 dC η) (hθ : IsQuasiIso 𝒜 dA ℬ dB θ) :
    IsQuasiIso 𝒜 dA 𝒞 dC (η.comp θ) where
  map_mem_grade n a ha := hη.map_mem_grade n _ (hθ.map_mem_grade n a ha)
  map_differential a := by
    rw [RingHom.comp_apply, hθ.map_differential, hη.map_differential, RingHom.comp_apply]
  exists_differential_eq n a ha hda c hc hdc := by
    obtain ⟨b, hb, hdb⟩ := hη.exists_differential_eq n (θ a) (hθ.map_mem_grade n a ha)
      (by rw [← hθ.map_differential, hda, map_zero]) c hc hdc
    exact hθ.exists_differential_eq n a ha hda b hb hdb
  exists_map_add_differential n c hc hdc := by
    obtain ⟨b, hb, hdb, c', hc', hdc'⟩ := hη.exists_map_add_differential n c hc hdc
    obtain ⟨a, ha, hda, b', hb', hdb'⟩ := hθ.exists_map_add_differential n b hb hdb
    refine ⟨a, ha, hda, c' + η b', add_mem hc' (hη.map_mem_grade _ b' hb'), ?_⟩
    rw [map_add, hdc', ← hη.map_differential, hdb', map_sub, RingHom.comp_apply]
    abel

/-- Along a quasi-isomorphism $A \to B$, every cycle of degree $m$ of $A$ is a boundary if and
only if every cycle of degree $m$ of $B$ is a boundary. -/
theorem IsQuasiIso.forall_exists_differential_eq_iff (h : IsQuasiIso 𝒜 dA ℬ dB θ) (m : ℕ) :
    (∀ a ∈ 𝒜 m, dA a = 0 → ∃ c ∈ 𝒜 (m + 1), dA c = a) ↔
      ∀ b ∈ ℬ m, dB b = 0 → ∃ c ∈ ℬ (m + 1), dB c = b := by
  refine ⟨fun hA b hb hdb ↦ ?_, fun hB a ha hda ↦ ?_⟩
  · obtain ⟨a, ha, hda, b', hb', hdb'⟩ := h.exists_map_add_differential m b hb hdb
    obtain ⟨c, hc, rfl⟩ := hA a ha hda
    refine ⟨b' + θ c, add_mem hb' (h.map_mem_grade _ c hc), ?_⟩
    rw [map_add, hdb', ← h.map_differential]
    abel
  · obtain ⟨b, hb, hdb⟩ := hB (θ a) (h.map_mem_grade m a ha)
      (by rw [← h.map_differential, hda, map_zero])
    exact h.exists_differential_eq m a ha hda b hb hdb

variable [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] [GradedAlgebra ℬ]
  [IsDifferentialGradedAlgebra ℬ dB]

/-- Along a quasi-isomorphism $\theta : A \to B$, a relation
$\theta(a) = \sum_{i \in s} \theta(z_i) b_i + \partial c$ between a cycle $a$ of $A$ and cycles
$b_i$ of $B$, with cycles $z_i$ of $A$ of degree $d$ as coefficients, lifts to a relation
$a = \sum_{i \in s} z_i a_i + \partial c'$ in $A$ with cycles $a_i$. -/
theorem IsQuasiIso.exists_eq_sum_mul_add_differential (h : IsQuasiIso 𝒜 dA ℬ dB θ)
    {d n : ℕ} {ι : Type*} {z : ι → A} (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0)
    (s : Finset ι) {a : A} (ha : a ∈ 𝒜 (d + n)) (hda : dA a = 0) {b : ι → B}
    (hb : ∀ i, b i ∈ ℬ n) (hdb : ∀ i, dB (b i) = 0) {c : B} (hc : c ∈ ℬ (d + n + 1))
    (hac : θ a = ∑ i ∈ s, θ (z i) * b i + dB c) :
    ∃ (a' : ι → A) (c' : A), (∀ i, a' i ∈ 𝒜 n) ∧ (∀ i, dA (a' i) = 0) ∧
      c' ∈ 𝒜 (d + n + 1) ∧ a = ∑ i ∈ s, z i * a' i + dA c' := by
  choose a' ha' hda' e he hde using fun i ↦ h.exists_map_add_differential n (b i) (hb i) (hdb i)
  obtain ⟨c₁, hc₁, hdc₁⟩ :=
    IsDifferentialGradedAlgebra.exists_differential_eq_sum_mul_differential (dA := dB) s
      (fun i ↦ h.map_mem_grade d _ (hz i)) (fun i ↦ by rw [← h.map_differential, hdz, map_zero]) he
  have hmem := sum_mul_mem_grade s hz ha'
  have hcyc := IsDifferentialGradedAlgebra.differential_sum_mul_eq_zero s hz hdz ha' hda'
  obtain ⟨c', hc', hdc'⟩ := h.exists_differential_eq (d + n) (a - ∑ i ∈ s, z i * a' i)
    (sub_mem ha hmem) (by rw [map_sub, hda, hcyc, sub_zero]) (c₁ + c) (add_mem hc₁ hc) (by
      rw [map_add, hdc₁, map_sub, hac, map_sum]
      simp only [map_mul, hde, mul_sub, Finset.sum_sub_distrib]
      abel)
  exact ⟨a', c', ha', hda', hc', by rw [hdc']; abel⟩

/-- Along a quasi-isomorphism $\theta : A \to B$, a relation
$\theta(z_j) x = \sum_{i \in s} \theta(z_i) y_i + \partial c$ between cycles $x$, $y_i$ of degree
$k$ of $B$, with cycles $z_i$ of $A$ of degree $d$ as coefficients, comes from a relation
$z_j a = \sum_{i \in s} z_i b_i + \partial c_0$ between cycles of $A$, where $x$ differs from
$\theta(a)$ by a boundary. -/
theorem IsQuasiIso.exists_mul_eq_sum_mul_add_differential (h : IsQuasiIso 𝒜 dA ℬ dB θ)
    {d k : ℕ} {ι : Type*} {z : ι → A} (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0) (j : ι)
    (s : Finset ι) {x : B} (hx : x ∈ ℬ k) (hdx : dB x = 0) {y : ι → B}
    (hy : ∀ i, y i ∈ ℬ k) (hdy : ∀ i, dB (y i) = 0) {c : B} (hc : c ∈ ℬ (d + k + 1))
    (hxc : θ (z j) * x = ∑ i ∈ s, θ (z i) * y i + dB c) :
    ∃ a ∈ 𝒜 k, dA a = 0 ∧ (∃ x' ∈ ℬ (k + 1), dB x' = x - θ a) ∧
      ∃ b : ι → A, (∀ i, b i ∈ 𝒜 k) ∧ (∀ i, dA (b i) = 0) ∧
        ∃ c₀ ∈ 𝒜 (d + k + 1), z j * a = ∑ i ∈ s, z i * b i + dA c₀ := by
  have hθz (i : ι) : θ (z i) ∈ ℬ d := h.map_mem_grade d _ (hz i)
  have hdθz (i : ι) : dB (θ (z i)) = 0 := by rw [← h.map_differential, hdz, map_zero]
  obtain ⟨a, ha, hda, x', hx', hdx'⟩ := h.exists_map_add_differential k x hx hdx
  choose b hb hdb y' hy' hdy' using fun i ↦ h.exists_map_add_differential k (y i) (hy i) (hdy i)
  obtain ⟨c₁, hc₁, hdc₁⟩ :=
    IsDifferentialGradedAlgebra.exists_differential_eq_mul_differential (hθz j) (hdθz j) hx'
  obtain ⟨c₂, hc₂, hdc₂⟩ :=
    IsDifferentialGradedAlgebra.exists_differential_eq_sum_mul_differential s hθz hdθz hy'
  have hmem := sum_mul_mem_grade s hz hb
  have hcyc := IsDifferentialGradedAlgebra.differential_sum_mul_eq_zero s hz hdz hb hdb
  obtain ⟨c₀, hc₀, hdc₀⟩ := h.exists_differential_eq (d + k) (z j * a - ∑ i ∈ s, z i * b i)
    (sub_mem (SetLike.mul_mem_graded (hz j) ha) hmem)
    (by rw [map_sub, IsDifferentialGradedAlgebra.differential_mul_eq_zero (hz j) (hdz j) ha hda,
      hcyc, sub_zero])
    (c + c₂ - c₁) (sub_mem (add_mem hc hc₂) hc₁) (by
      rw [map_sub, map_add, hdc₁, hdc₂, hdx', map_sub, map_sum]
      simp only [map_mul, hdy', mul_sub, Finset.sum_sub_distrib, hxc]
      abel)
  exact ⟨a, ha, hda, ⟨x', hx', hdx'⟩, b, hb, hdb, c₀, hc₀, by rw [hdc₀]; abel⟩

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] [GradedAlgebra ℬ]
  [IsDifferentialGradedAlgebra ℬ dB] in
/-- A quasi-isomorphism carries a relation
$z_j a = \sum_{i \in s} z_i b_i + \partial c$ of $A$ to the same relation between the images. -/
private theorem IsQuasiIso.map_mul_eq_sum_map_mul_add_differential (h : IsQuasiIso 𝒜 dA ℬ dB θ)
    {ι : Type*} {z : ι → A} {j : ι} {s : Finset ι} {a c : A} {b : ι → A}
    (hac : z j * a = ∑ i ∈ s, z i * b i + dA c) :
    θ (z j) * θ a = ∑ i ∈ s, θ (z i) * θ (b i) + dB (θ c) := by
  rw [← map_mul, hac, map_add, map_sum, h.map_differential]
  simp only [map_mul]

/-- Along a quasi-isomorphism $\theta : A \to B$, if the classes of cycles $z_1, \dots, z_r$ of
degree $d$ of $A$ form a regular sequence on $H(A)$, then the classes of
$\theta(z_1), \dots, \theta(z_r)$ form a regular sequence on $H(B)$. -/
theorem IsQuasiIso.isRegularCycleSequence_map (h : IsQuasiIso 𝒜 dA ℬ dB θ) {d r : ℕ}
    {z : Fin r → A} (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0)
    (hA : IsRegularCycleSequence 𝒜 dA d z) :
    IsRegularCycleSequence ℬ dB d fun i ↦ θ (z i) where
  exists_differential_eq_of_lt j m hm x hx hdx y hy hdy c hc hxc := by
    obtain ⟨a, ha, hda, ⟨x', hx', hdx'⟩, b, hb, hdb, c₀, hc₀, hac⟩ :=
      h.exists_mul_eq_sum_mul_add_differential hz hdz j _ hx hdx hy hdy hc hxc
    obtain ⟨c', hc', rfl⟩ := hA.exists_differential_eq_of_lt j m hm a ha hda b hb hdb c₀ hc₀ hac
    refine ⟨x' + θ c', add_mem hx' (h.map_mem_grade _ c' hc'), ?_⟩
    rw [map_add, hdx', ← h.map_differential]
    abel
  exists_eq_sum_mul_add_differential j n x hx hdx y hy hdy c hc hxc := by
    obtain ⟨a, ha, hda, ⟨x', hx', hdx'⟩, b, hb, hdb, c₀, hc₀, hac⟩ :=
      h.exists_mul_eq_sum_mul_add_differential hz hdz j _ hx hdx hy hdy hc hxc
    obtain ⟨a', c', ha', hda', hc', rfl⟩ :=
      hA.exists_eq_sum_mul_add_differential j n a ha hda b hb hdb c₀ hc₀ hac
    refine ⟨fun i ↦ θ (a' i), x' + θ c', fun i ↦ h.map_mem_grade n _ (ha' i),
      fun i ↦ by rw [← h.map_differential, hda', map_zero],
      add_mem hx' (h.map_mem_grade _ c' hc'), ?_⟩
    rw [map_add, hdx', ← h.map_differential, map_add, map_sum]
    simp only [map_mul]
    abel

/-- Along a quasi-isomorphism $\theta : A \to B$, if the classes of the images
$\theta(z_1), \dots, \theta(z_r)$ of cycles of degree $d$ of $A$ form a regular sequence on
$H(B)$, then the classes of $z_1, \dots, z_r$ form a regular sequence on $H(A)$. -/
theorem IsQuasiIso.isRegularCycleSequence_of_map (h : IsQuasiIso 𝒜 dA ℬ dB θ) {d r : ℕ}
    {z : Fin r → A} (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0)
    (hB : IsRegularCycleSequence ℬ dB d fun i ↦ θ (z i)) :
    IsRegularCycleSequence 𝒜 dA d z where
  exists_differential_eq_of_lt j m hm a ha hda b hb hdb c hc hac := by
    obtain ⟨c', hc', hdc'⟩ := hB.exists_differential_eq_of_lt j m hm (θ a) (h.map_mem_grade m a ha)
      (by rw [← h.map_differential, hda, map_zero]) (fun i ↦ θ (b i))
      (fun i ↦ h.map_mem_grade m _ (hb i))
      (fun i ↦ by rw [← h.map_differential, hdb, map_zero]) (θ c) (h.map_mem_grade _ c hc)
      (h.map_mul_eq_sum_map_mul_add_differential hac)
    exact h.exists_differential_eq m a ha hda c' hc' hdc'
  exists_eq_sum_mul_add_differential j n a ha hda b hb hdb c hc hac := by
    obtain ⟨a', c', ha', hda', hc', hac'⟩ := hB.exists_eq_sum_mul_add_differential j n (θ a)
      (h.map_mem_grade _ a ha) (by rw [← h.map_differential, hda, map_zero]) (fun i ↦ θ (b i))
      (fun i ↦ h.map_mem_grade _ _ (hb i)) (fun i ↦ by rw [← h.map_differential, hdb, map_zero])
      (θ c) (h.map_mem_grade _ c hc) (h.map_mul_eq_sum_map_mul_add_differential hac)
    exact h.exists_eq_sum_mul_add_differential hz hdz _ ha hda ha' hda' hc' hac'

/-- Along a quasi-isomorphism $\theta : A \to B$, the classes of cycles $z_1, \dots, z_r$ of
degree $d$ of $A$ form a regular sequence on $H(A)$ if and only if the classes of
$\theta(z_1), \dots, \theta(z_r)$ form a regular sequence on $H(B)$. -/
theorem IsQuasiIso.isRegularCycleSequence_iff (h : IsQuasiIso 𝒜 dA ℬ dB θ) {d r : ℕ}
    (z : Fin r → A) (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0) :
    IsRegularCycleSequence 𝒜 dA d z ↔ IsRegularCycleSequence ℬ dB d fun i ↦ θ (z i) :=
  ⟨h.isRegularCycleSequence_map hz hdz, h.isRegularCycleSequence_of_map hz hdz⟩

/-- Along a quasi-isomorphism $\theta : A \to B$, the classes of cycles $z_1, \dots, z_r$ of
degree $d$ of $A$ generate $H(A)$ in the degrees at least $d$ if and only if the classes of
$\theta(z_1), \dots, \theta(z_r)$ generate $H(B)$ in the degrees at least $d$. -/
theorem IsQuasiIso.isHomologyGeneratedFrom_iff (h : IsQuasiIso 𝒜 dA ℬ dB θ) {d : ℕ}
    {ι : Type*} [Fintype ι] (z : ι → A) (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0) :
    IsHomologyGeneratedFrom 𝒜 dA d z ↔ IsHomologyGeneratedFrom ℬ dB d fun i ↦ θ (z i) := by
  refine ⟨fun hA n b hb hdb ↦ ?_, fun hB n a ha hda ↦ ?_⟩
  · obtain ⟨a, ha, hda, b', hb', hdb'⟩ := h.exists_map_add_differential _ b hb hdb
    obtain ⟨a', c', ha', hda', hc', rfl⟩ := hA n a ha hda
    refine ⟨fun i ↦ θ (a' i), b' + θ c', fun i ↦ h.map_mem_grade n _ (ha' i),
      fun i ↦ by rw [← h.map_differential, hda', map_zero],
      add_mem hb' (h.map_mem_grade _ c' hc'), ?_⟩
    rw [map_add, hdb', ← h.map_differential, map_add, map_sum]
    simp only [map_mul]
    abel
  · obtain ⟨b, c, hb, hdb, hc, hac⟩ := hB n (θ a) (h.map_mem_grade _ a ha)
      (by rw [← h.map_differential, hda, map_zero])
    exact h.exists_eq_sum_mul_add_differential hz hdz _ ha hda hb hdb hc hac

end DividedPowers.TateResolution
