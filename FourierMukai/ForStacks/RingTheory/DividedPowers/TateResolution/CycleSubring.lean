/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.HomologyIso
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableDifferential
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.SquareZeroLiftStage

/-!
# The ring of cycles and the homology ring

The cycles of a differential graded algebra $A$ form a subring $Z(A)$, in which the boundaries form
a two-sided ideal, and $H(A) = Z(A)/B(A)$.  A ring $L$ is thus identified with $H(A)$ by a
surjective ring homomorphism $Z(A) \to L$ whose kernel consists of the boundaries.  If
quasi-isomorphisms $A \leftarrow K \to \Lambda$ are given and $\Lambda$ has the zero differential,
there is such a homomorphism $Z(A) \to \Lambda$.

## Main definitions

* `DividedPowers.TateResolution.cycleSubring`: the subring $Z(A)$ of the cycles.

## Main results

* `DividedPowers.TateResolution.IsQuasiIso.exists_sub_mem_range`,
  `DividedPowers.TateResolution.IsQuasiIso.mem_range_of_map_mem_range`: a quasi-isomorphism is
  surjective and injective on homology, for cycles that need not be homogeneous.
* `DividedPowers.TateResolution.IsQuasiIso.exists_ringHom_cycleSubring`: the homomorphism
  $Z(A) \to \Lambda$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §1.3 and Theorem 6.1.8.

## Tags

differential graded algebra, homology, cycle, quasi-isomorphism
-/

@[expose] public section

namespace DividedPowers.TateResolution

/-! ### The subring of cycles -/

section CycleSubring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 dA]

/-- The subring $Z(A)$ of the cycles of a differential graded algebra. -/
def cycleSubring : Subring A where
  carrier := {x | dA x = 0}
  mul_mem' := IsDifferentialGradedAlgebra.mul_mem_ker 𝒜
  one_mem' := IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (SetLike.one_mem_graded 𝒜)
  add_mem' {x y} hx hy := by
    change dA (x + y) = 0
    rw [map_add, show dA x = 0 from hx, show dA y = 0 from hy, add_zero]
  zero_mem' := map_zero dA
  neg_mem' {x} hx := by
    change dA (-x) = 0
    rw [map_neg, show dA x = 0 from hx, neg_zero]

/-- An element lies in the subring of cycles if and only if its differential vanishes. -/
@[simp]
theorem mem_cycleSubring_iff {x : A} : x ∈ cycleSubring 𝒜 dA ↔ dA x = 0 :=
  Iff.rfl

end CycleSubring

variable {Q R P K A L : Type*} [CommRing Q] [CommRing R] [CommRing P] [Ring K] [Algebra Q K]
  [Ring A] [Algebra R A] [Ring L] [Algebra P L]
  {𝒦 : ℕ → Submodule Q K} {dK : K →ₗ[Q] K} {𝒜 : ℕ → Submodule R A} {dA : A →ₗ[R] A}
  {ℒ : ℕ → Submodule P L} [GradedAlgebra 𝒦] [IsDifferentialGradedAlgebra 𝒦 dK] [GradedAlgebra 𝒜]
  [IsDifferentialGradedAlgebra 𝒜 dA] {θ : K →+* A} {η : K →+* L}

/-! ### Quasi-isomorphisms and cycles that need not be homogeneous -/

omit [GradedAlgebra 𝒦] [IsDifferentialGradedAlgebra 𝒦 dK] in
/-- Along a quasi-isomorphism $\theta : K \to A$, every cycle of $A$ is the image of a cycle of $K$
up to a boundary. -/
theorem IsQuasiIso.exists_sub_mem_range (h : IsQuasiIso 𝒦 dK 𝒜 dA θ) {x : A} (hx : dA x = 0) :
    ∃ u, dK u = 0 ∧ x - θ u ∈ LinearMap.range dA := by
  choose u _ hdu w _ hdw using fun m ↦ h.exists_map_add_differential m (gradedPart 𝒜 x m)
    (gradedPart_mem 𝒜 x m) (mem_homogeneousCycles_iff.1 (gradedPart_mem_homogeneousCycles hx m)).2
  obtain ⟨s, hs⟩ := exists_gradedPart_decomposition 𝒜 x
  refine ⟨∑ m ∈ s, u m, by rw [map_sum, Finset.sum_eq_zero fun m _ ↦ hdu m], ∑ m ∈ s, w m, ?_⟩
  conv_rhs => rw [hs]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ hdw m

/-- Along a quasi-isomorphism $\theta : K \to A$, a cycle of $K$ whose image is a boundary is a
boundary. -/
theorem IsQuasiIso.mem_range_of_map_mem_range (h : IsQuasiIso 𝒦 dK 𝒜 dA θ) {u : K}
    (hu : dK u = 0) (hθu : θ u ∈ LinearMap.range dA) : u ∈ LinearMap.range dK := by
  refine mem_of_forall_gradedPart_mem (𝒜 := 𝒦) fun m ↦ ?_
  obtain ⟨w, hw, hdw⟩ := mem_homogeneousBoundaries_iff.1
    (gradedPart_mem_homogeneousBoundaries (𝒜 := 𝒜) hθu m)
  rw [gradedPart_ringHom 𝒦 𝒜 θ h.map_mem_grade] at hdw
  obtain ⟨v, -, hdv⟩ := h.exists_differential_eq m _ (gradedPart_mem 𝒦 u m)
    (mem_homogeneousCycles_iff.1 (gradedPart_mem_homogeneousCycles hu m)).2 w hw hdw
  exact ⟨v, hdv⟩

/-! ### The homology ring -/

/-- Along quasi-isomorphisms $\theta : K \to A$ and $\eta : K \to \Lambda$, where $\Lambda$ has the
zero differential, the image $\eta(u)$ of a cycle `u` of $K$ depends only on the homology class of
$\theta(u)$. -/
theorem IsQuasiIso.map_eq_map_of_sub_mem_range (h : IsQuasiIso 𝒦 dK 𝒜 dA θ)
    (h' : IsQuasiIso 𝒦 dK ℒ 0 η) {x : A} {u v : K} (hu : dK u = 0) (hv : dK v = 0)
    (hxu : x - θ u ∈ LinearMap.range dA) (hxv : x - θ v ∈ LinearMap.range dA) : η u = η v := by
  obtain ⟨w, hw⟩ := h.mem_range_of_map_mem_range (u := u - v)
    (by rw [map_sub, hu, hv, sub_zero]) (by
    rw [map_sub, ← sub_sub_sub_cancel_left _ _ x]
    exact sub_mem hxv hxu)
  rw [← sub_eq_zero, ← map_sub, ← hw, h'.map_differential, LinearMap.zero_apply]

/-- Along quasi-isomorphisms $\theta : K \to A$ and $\eta : K \to \Lambda$, where $\Lambda$ has the
zero differential, there is a ring homomorphism from the ring of cycles of $A$ to $\Lambda$ which
sends every cycle in the class of $\theta(u)$ to $\eta(u)$, for every cycle `u` of $K$. -/
theorem IsQuasiIso.exists_ringHom_apply_eq (h : IsQuasiIso 𝒦 dK 𝒜 dA θ)
    (h' : IsQuasiIso 𝒦 dK ℒ 0 η) :
    ∃ Φ : cycleSubring 𝒜 dA →+* L, ∀ (x : cycleSubring 𝒜 dA) (u : K), dK u = 0 →
      (x : A) - θ u ∈ LinearMap.range dA → Φ x = η u := by
  choose f hf hxf using fun x : cycleSubring 𝒜 dA ↦ h.exists_sub_mem_range x.2
  have key {x : cycleSubring 𝒜 dA} {u : K} (hu : dK u = 0)
      (hxu : (x : A) - θ u ∈ LinearMap.range dA) : η (f x) = η u :=
    h.map_eq_map_of_sub_mem_range h' (hf x) hu (hxf x) hxu
  refine ⟨{ toFun := fun x ↦ η (f x), map_one' := ?_, map_zero' := ?_, map_mul' := fun x y ↦ ?_,
            map_add' := fun x y ↦ ?_ }, fun x u hu hxu ↦ key hu hxu⟩
  · exact (key ((mem_cycleSubring_iff 𝒦 dK).1 (one_mem _))
      (by rw [map_one, Subring.coe_one, sub_self]; exact zero_mem _)).trans (map_one η)
  · refine (key ((cycleSubring 𝒦 dK).mul_mem (hf x) (hf y)) ?_).trans (map_mul η _ _)
    have e : ((x * y : cycleSubring 𝒜 dA) : A) - θ (f x * f y) =
        ((x : A) - θ (f x)) * y + θ (f x) * ((y : A) - θ (f y)) := by
      rw [map_mul, Subring.coe_mul, sub_mul, mul_sub, sub_add_sub_cancel]
    rw [e]
    exact add_mem (IsDifferentialGradedAlgebra.mul_mem_range_of_mem_range 𝒜 (hxf x) y.2)
      (IsDifferentialGradedAlgebra.mul_mem_range 𝒜
        (by rw [← h.map_differential, hf x, map_zero]) (hxf y))
  · exact (key (map_zero dK)
      (by rw [map_zero, Subring.coe_zero, sub_self]; exact zero_mem _)).trans (map_zero η)
  · refine (key ((cycleSubring 𝒦 dK).add_mem (hf x) (hf y)) ?_).trans (map_add η _ _)
    rw [map_add, Subring.coe_add, add_sub_add_comm]
    exact add_mem (hxf x) (hxf y)

/-- **The homology ring along quasi-isomorphisms.**  Let $\theta : K \to A$ and
$\eta : K \to \Lambda$ be quasi-isomorphisms of differential graded algebras, where $\Lambda$ has
the zero differential.  Then $H(A) \cong \Lambda$: there is a surjective ring homomorphism from the
ring of cycles of $A$ to $\Lambda$, preserving the degrees, whose kernel consists of the boundaries,
and which sends $\theta(u)$ to $\eta(u)$ for every cycle `u` of $K$. -/
theorem IsQuasiIso.exists_ringHom_cycleSubring [GradedAlgebra ℒ] [IsDifferentialGradedAlgebra ℒ 0]
    (h : IsQuasiIso 𝒦 dK 𝒜 dA θ) (h' : IsQuasiIso 𝒦 dK ℒ 0 η) :
    ∃ Φ : cycleSubring 𝒜 dA →+* L, Function.Surjective Φ ∧
      (∀ x : cycleSubring 𝒜 dA, Φ x = 0 ↔ (x : A) ∈ LinearMap.range dA) ∧
      (∀ (n : ℕ) (x : cycleSubring 𝒜 dA), (x : A) ∈ 𝒜 n → Φ x ∈ ℒ n) ∧
      ∀ (x : cycleSubring 𝒜 dA) (u : K), dK u = 0 → θ u = x → Φ x = η u := by
  obtain ⟨Φ, hΦ⟩ := h.exists_ringHom_apply_eq h'
  refine ⟨Φ, fun l ↦ ?_, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, fun n x hx ↦ ?_, fun x u hu hxu ↦ ?_⟩
  · obtain ⟨u, hu, hl⟩ := h'.exists_sub_mem_range (x := l) rfl
    rw [LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero] at hl
    exact ⟨⟨θ u, (h.map_differential u).symm.trans (by rw [hu, map_zero])⟩,
      (hΦ _ u hu (by rw [sub_self]; exact zero_mem _)).trans hl.symm⟩
  · obtain ⟨u, hu, hxu⟩ := h.exists_sub_mem_range x.2
    obtain ⟨w, hw⟩ := h'.mem_range_of_map_mem_range hu (by
      rw [← hΦ x u hu hxu, hx]; exact zero_mem _)
    have hx' := add_mem hxu (⟨θ w, by rw [← h.map_differential, hw]⟩ :
      θ u ∈ LinearMap.range dA)
    rwa [sub_add_cancel] at hx'
  · exact (hΦ x 0 (map_zero dK) (by rwa [map_zero, sub_zero])).trans (map_zero η)
  · obtain ⟨u, hu, hdu, w, -, hdw⟩ := h.exists_map_add_differential n x hx x.2
    exact hΦ x u hdu ⟨w, hdw⟩ ▸ h'.map_mem_grade n u hu
  · exact hΦ x u hu (by rw [hxu, sub_self]; exact zero_mem _)

end DividedPowers.TateResolution
