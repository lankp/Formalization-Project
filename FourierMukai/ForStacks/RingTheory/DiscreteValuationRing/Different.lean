/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Trace.Defs
public import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationIndex
import FourierMukai.ForMathlib.RingTheory.Trace.IdempotentLift

/-!
# The different of a tamely ramified extension of discrete valuation rings

## Main results

* `addVal_add_one_eq_ramificationIdx_of_trace`: in residue characteristic zero the trace is
  $\pi^{r-1}$ times a generator of the linear forms, for a uniformizer $\pi$ of the extension and
  its ramification index `r`.
-/

public section

open IsLocalRing IsDiscreteValuationRing Stacks.DiscreteValuationRing.Ramification

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] [Module.Free A C]

/-- A linear form on a free module with values in $pA$ is `p` times a linear form. -/
theorem exists_forall_eq_mul_of_forall_mem_maximalIdeal [IsDomain A]
    [IsDiscreteValuationRing A] {p : A} (hp : Irreducible p) (f : C →ₗ[A] A)
    (hf : ∀ x, f x ∈ maximalIdeal A) : ∃ g : C →ₗ[A] A, ∀ x, f x = p * g x := by
  let b := Module.Free.chooseBasis A C
  have h (i) : ∃ a, f (b i) = p * a :=
    Ideal.mem_span_singleton.1 (hp.maximalIdeal_eq ▸ hf (b i))
  choose a ha using h
  refine ⟨b.constr A a, fun x ↦ LinearMap.congr_fun (g := p • b.constr A a) (b.ext fun i ↦ ?_) x⟩
  simp [ha, b.constr_basis]

/-- Let `l` be a linear form on `C` such that every linear form is a multiple of `l` near the prime
ideal $\mathfrak{n}$.  An element `d` with $l(dC) = 0$ is zero near $\mathfrak{n}$. -/
theorem exists_notMem_mul_eq_zero [Module.Finite A C] (n : Ideal C) [n.IsPrime] {l : C →ₗ[A] A}
    (hl : ∀ f : C →ₗ[A] A, ∃ v ∉ n, ∃ b, ∀ x, f (v * x) = l (b * x)) {d : C}
    (hd : ∀ x, l (d * x) = 0) : ∃ v ∉ n, v * d = 0 := by
  let b := Module.Free.chooseBasis A C
  choose v hv c hc using fun i ↦ hl (b.coord i)
  refine ⟨∏ i, v i, fun h ↦ ?_, b.ext_elem fun i ↦ ?_⟩
  · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
    exact hv i hi
  · obtain ⟨z, hz⟩ := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
    have h1 := hc i (z * d)
    rw [show c i * (z * d) = d * (c i * z) by ring, hd] at h1
    simpa [hz, mul_assoc] using h1

variable {B : Type*} [IsDomain A] [IsDiscreteValuationRing A] [CharZero (ResidueField A)]
  [Module.Finite A C] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] [Algebra C B] [IsScalarTower A C B] [FaithfulSMul A B]

/-- A discrete valuation ring `B` which is the local ring of `C` at $\mathfrak{n}$ has a uniformizer
in $\mathfrak{n}$. -/
private theorem exists_mem_addVal_eq_one {B C : Type*} [CommRing C] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra C B] (n : Ideal C) [n.IsPrime]
    [IsLocalization.AtPrime B n] : ∃ w ∈ n, addVal B (algebraMap C B w) = 1 := by
  have hunit {v : C} (hv : v ∉ n) : IsUnit (algebraMap C B v) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff B n v).2 hv
  obtain ⟨q, hq⟩ := exists_irreducible B
  obtain ⟨w, s, rfl⟩ := IsLocalization.exists_mk'_eq n.primeCompl q
  have h3 : algebraMap C B w = IsLocalization.mk' B w s * algebraMap C B s :=
    (IsLocalization.mk'_spec B w s).symm
  refine ⟨w, ?_, ?_⟩
  · by_contra hw
    exact hq.not_isUnit (isUnit_of_mul_isUnit_left (h3 ▸ hunit hw))
  · rw [h3, addVal_mul, addVal_uniformizer hq, ← (hunit s.2).unit_spec, addVal_eq_zero_of_unit,
      add_zero]

section Trace

variable (n : Ideal C) [n.IsPrime] {l : C →ₗ[A] A} {u e : C} {p : A}

omit [IsDomain A] [IsDiscreteValuationRing A] [CharZero (ResidueField A)] [Module.Finite A C]
  [Module.Free A C] [IsDomain B] [IsDiscreteValuationRing B] [FaithfulSMul A B] in
/-- If $\operatorname{Tr}(ux) = l(ex)$ for all `x`, then the uniformizer of `A` does not divide `e`
in the local ring at $\mathfrak{n}$. -/
private theorem not_dvd_of_trace_eq [IsLocalRing A] [IsLocalization.AtPrime B n]
    (hp : p ∈ maximalIdeal A) {c : C}
    (hcu : ∀ u ∉ n, ∃ y, u * y * c - c ∈ Ideal.span {algebraMap A C p})
    (hc : Algebra.trace A C c ∉ maximalIdeal A) (hu : u ∉ n)
    (h : ∀ x, Algebra.trace A C (u * x) = l (e * x)) :
    ¬ algebraMap A B p ∣ algebraMap C B e := by
  rintro ⟨z, hz⟩
  obtain ⟨z, v, rfl⟩ := IsLocalization.exists_mk'_eq n.primeCompl z
  rw [IsScalarTower.algebraMap_apply A C B, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.eq_mk'_iff_mul_eq, ← map_mul,
    IsLocalization.eq_iff_exists n.primeCompl] at hz
  obtain ⟨s, hs⟩ := hz
  obtain ⟨y, hy⟩ := hcu (s * (u * v)) (n.primeCompl.mul_mem s.2 (n.primeCompl.mul_mem hu v.2))
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hy
  refine hc ?_
  have h3 : c = u * (s * v * y * c) - p • t := by
    rw [Algebra.smul_def, ← ht]
    ring
  have h4 : e * (s * v * y * c) = p • (s * z * y * c) := by
    rw [Algebra.smul_def]
    linear_combination (y * c) * hs
  rw [h3, map_sub, h, h4, map_smul, map_smul]
  exact sub_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hp)

omit [CharZero (ResidueField A)] [IsDomain B] [IsDiscreteValuationRing B] [FaithfulSMul A B] in
/-- If $\operatorname{Tr}(ux) = l(ex)$ for all `x`, then the uniformizer of `A` divides `we` in the
local ring at $\mathfrak{n}$, for `w` in $\mathfrak{n}$. -/
private theorem dvd_mul_of_trace_eq [IsLocalization.AtPrime B n] (hp : Irreducible p)
    (hl : ∀ f : C →ₗ[A] A, ∃ v ∉ n, ∃ b, ∀ x, f (v * x) = l (b * x)) {c w : C} (hcn : c ∉ n)
    (hw : ∀ x, Algebra.trace A C (c * w * x) ∈ maximalIdeal A)
    (h : ∀ x, Algebra.trace A C (u * x) = l (e * x)) :
    algebraMap A B p ∣ algebraMap C B w * algebraMap C B e := by
  have hunit {v : C} (hv : v ∉ n) : IsUnit (algebraMap C B v) :=
    IsLocalization.map_units B (⟨v, hv⟩ : n.primeCompl)
  obtain ⟨g, hg⟩ := exists_forall_eq_mul_of_forall_mem_maximalIdeal hp
    ((Algebra.trace A C).comp (LinearMap.mulLeft A (c * w))) hw
  obtain ⟨v, hv, b, hb⟩ := hl g
  obtain ⟨v', hv', hd⟩ := exists_notMem_mul_eq_zero n hl
    (d := c * v * (w * e) - algebraMap A C p * (b * u)) fun x ↦ by
      have h3 := (h (c * w * (v * x))).symm
      have h4 := hg (v * (u * x))
      rw [hb, ← mul_assoc b] at h4
      rw [sub_mul, map_sub, sub_eq_zero, mul_assoc (algebraMap A C p), ← Algebra.smul_def,
        map_smul, smul_eq_mul]
      refine (congrArg l (by ring)).trans (h3.trans ((congrArg (Algebra.trace A C) ?_).trans h4))
      rw [LinearMap.mulLeft_apply]
      ring
  have h5 := congrArg (algebraMap C B) hd
  rw [map_mul, map_zero, (hunit hv').mul_right_eq_zero, map_sub, sub_eq_zero, map_mul, map_mul,
    map_mul, map_mul, ← IsScalarTower.algebraMap_apply] at h5
  exact ((hunit hcn).mul (hunit hv)).dvd_mul_left.1 ⟨_, h5⟩

end Trace

/-- Let `A` be a discrete valuation ring with residue field of characteristic zero, `C` a finite
free `A`-algebra whose local ring `B` at a prime ideal $\mathfrak{n}$ is a discrete valuation ring
with ramification index `r` over `A`, and `l` a linear form on `C` which generates
$\operatorname{Hom}_A(C, A)$ near $\mathfrak{n}$.  If $\operatorname{Tr}_{C/A} = (e/u) l$ with
$u \notin \mathfrak{n}$, then `e` has valuation $r - 1$ in `B`.  This is the exponent of the
different of a tamely ramified extension. -/
theorem addVal_add_one_eq_ramificationIdx_of_trace (n : Ideal C) [n.IsPrime]
    [IsLocalization.AtPrime B n] [IsLocalHom (algebraMap A B)] {l : C →ₗ[A] A}
    (hl : ∀ f : C →ₗ[A] A, ∃ v ∉ n, ∃ b, ∀ x, f (v * x) = l (b * x)) {u e : C} (hu : u ∉ n)
    (h : ∀ x, Algebra.trace A C (u * x) = l (e * x)) :
    addVal B (algebraMap C B e) + 1 = ramificationIdx A B := by
  obtain ⟨p, hp⟩ := exists_irreducible A
  have hr := addVal_algebraMap_eq_ramificationIdx A B p hp
  have hpn : algebraMap A C p ∈ n := by
    by_contra hp'
    have := (IsLocalization.AtPrime.isUnit_to_map_iff B n _).2 hp'
    rw [← IsScalarTower.algebraMap_apply] at this
    exact hp.not_isUnit ((isUnit_map_iff (algebraMap A B) p).1 this)
  have hI : (maximalIdeal A).map (algebraMap A C) = Ideal.span {algebraMap A C p} := by
    rw [hp.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  obtain ⟨c, hcn, hcu, hc1, hc2⟩ := exists_trace_notMem_maximalIdeal (A := A) n
    (hI.trans_le ((Ideal.span_singleton_le_iff_mem _).2 hpn))
  obtain ⟨w, hwn, hw⟩ := exists_mem_addVal_eq_one (B := B) n
  have h1 := not_dvd_of_trace_eq (B := B) n ((mem_maximalIdeal _).2 hp.not_isUnit) (hI ▸ hcu) hc1
    hu h
  have h2 := dvd_mul_of_trace_eq (B := B) n hp hl hcn (hc2 w hwn) h
  rw [← addVal_le_iff_dvd] at h1 h2
  rw [addVal_mul, hw, hr, add_comm] at h2
  rw [hr, not_le] at h1
  exact le_antisymm (Order.add_one_le_of_lt h1) h2
