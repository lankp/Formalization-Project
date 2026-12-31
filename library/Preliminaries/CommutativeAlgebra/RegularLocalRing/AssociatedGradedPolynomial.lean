/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularLocalRing/AssociatedGradedPolynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGradedGenerators
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGradedGrading
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
import all Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The associated graded ring of a regular local ring

## Main definitions

* `AssociatedGraded.polyGradedHom`: the ring map `(A/I)[X_1, …, X_c] → Gr_I(A)` that sends `X_i` to
  the class of `x_i` in degree one, for elements `x_1, …, x_c` of `I`.

## Main results

* `AssociatedGraded.polyGradedHom_mem_grading`: it maps homogeneous polynomials of degree `n` to
  degree `n`.
* `AssociatedGraded.mem_grading_iff_exists_isHomogeneous`: it maps them onto `I^n/I^(n+1)` if
  `x_1, …, x_c` generates `I`.
* `AssociatedGraded.bijective_polyGradedHom`: it is bijective if `x_1, …, x_c` is quasi-regular and
  generates `I`.
* `IsRegularLocalRing.gradedRing_maximalIdeal_isPolynomialAlgebra`: for a regular local ring
  `(R, 𝔪, κ)` and a minimal generating sequence of `𝔪`, it is an isomorphism
  `κ[X_1, …, X_d] ≅ Gr_𝔪(R)`.

## References

* [Stacks Project, Tag 00NO](https://stacks.math.columbia.edu/tag/00NO)
* [Stacks Project, Tag 061P](https://stacks.math.columbia.edu/tag/061P)
* [Stacks Project, Tag 07VD](https://stacks.math.columbia.edu/tag/07VD)
-/

@[expose] public section

universe u

namespace AssociatedGraded

open DirectSum

variable {A : Type u} [CommRing A]

/-! ### Products of homogeneous classes -/

/-- A product of elements of the ideal powers `I ^ d i` lies in `I ^ ∑ d i`. -/
theorem prod_mem_pow_sum (I : Ideal A) {c : ℕ} (d : Fin c → ℕ) (y : Fin c → A)
    (hy : ∀ i, y i ∈ I ^ d i) (s : Finset (Fin c)) :
    ∏ i ∈ s, y i ∈ I ^ ∑ i ∈ s, d i :=
  Finset.prod_pow_eq_pow_sum s d I ▸ Ideal.prod_mem_prod fun i _ ↦ hy i

/-- The class of an element of an ideal power depends only on the degree and the element. -/
theorem classOfPow_congr (I : Ideal A) {m n : ℕ} (hmn : m = n) {a : ↥(I ^ m)}
    {b : ↥(I ^ n)} (hab : (a : A) = (b : A)) : classOfPow I m a = classOfPow I n b := by
  cases hmn
  exact DFunLike.congr_arg _ (Subtype.ext hab)

/-- The class of `1` in degree `0` is the unit of the associated graded ring. -/
theorem classOfPow_zero_one (I : Ideal A) (h : (1 : A) ∈ I ^ 0) :
    classOfPow I 0 ⟨1, h⟩ = 1 := rfl

/-- The `k`-th power of the degree-one class of `a ∈ I` is the degree-`k` class of `a ^ k`. -/
theorem classOfPow_one_pow (I : Ideal A) {a : A} (h1 : a ∈ I ^ 1) (k : ℕ)
    (hk : a ^ k ∈ I ^ k) : (classOfPow I 1 ⟨a, h1⟩) ^ k = classOfPow I k ⟨a ^ k, hk⟩ := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact (classOfPow_zero_one I (by simp)).symm.trans
      (classOfPow_congr I rfl (by simp))
  | succ k ih =>
    rw [pow_succ, ih (by simpa [pow_one] using Ideal.pow_mem_pow (by simpa [pow_one] using h1) k),
      ← classOfPow_mul]
    exact classOfPow_congr I rfl (pow_succ a k).symm

/-- A product of homogeneous classes is the class of the product, in the sum of the degrees. -/
theorem prod_classOfPow (I : Ideal A) {c : ℕ} (d : Fin c → ℕ) (y : Fin c → A)
    (hy : ∀ i, y i ∈ I ^ d i) :
    ∀ (s : Finset (Fin c)) (n : ℕ) (z : A) (hz : z ∈ I ^ n), ∑ i ∈ s, d i = n →
      ∏ i ∈ s, y i = z →
      ∏ i ∈ s, classOfPow I (d i) ⟨y i, hy i⟩ = classOfPow I n ⟨z, hz⟩ := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n z hz hn hzz
    rw [Finset.sum_empty] at hn
    rw [Finset.prod_empty] at hzz
    subst hn
    subst hzz
    rw [Finset.prod_empty]
    exact (classOfPow_zero_one I hz).symm
  | insert a s ha ih =>
    intro n z hz hn hzz
    rw [Finset.sum_insert ha] at hn
    rw [Finset.prod_insert ha] at hzz
    rw [Finset.prod_insert ha, ih _ _ (prod_mem_pow_sum I d y hy _) rfl rfl, ← classOfPow_mul]
    exact classOfPow_congr I hn hzz

/-! ### The degree-zero coefficient map -/

/-- The ring map `A → Gr_I(A)` onto degree `0`. -/
noncomputable def degreeZeroRingHom (I : Ideal A) : A →+* gradedRing I where
  toFun a := classOfPow I 0 ⟨a, by simp⟩
  map_one' := classOfPow_zero_one I (by simp)
  map_mul' a b := classOfPow_mul I 0 0 ⟨a, by simp⟩ ⟨b, by simp⟩
  map_zero' := map_zero (classOfPow I 0)
  map_add' a b := map_add (classOfPow I 0) ⟨a, by simp⟩ ⟨b, by simp⟩

/-- The ring map `A/I → Gr_I(A)` onto degree `0`. -/
noncomputable def quotientRingHom (I : Ideal A) : (A ⧸ I) →+* gradedRing I :=
  Ideal.Quotient.lift I (degreeZeroRingHom I) fun a ha ↦ by
    have hval : degreeZeroRingHom I a
        = DirectSum.of (fun n ↦ piece (M := A) I n) 0 (gradeZeroMk I a) := rfl
    rw [hval, (gradeZeroMk_eq_zero_iff I a).2 ha, map_zero]

/-- `quotientRingHom I` sends the residue class of `a` to the class of `a` in degree `0`. -/
theorem quotientRingHom_mk (I : Ideal A) (a : A) (h : a ∈ I ^ 0) :
    quotientRingHom I (Ideal.Quotient.mk I a) = classOfPow I 0 ⟨a, h⟩ := rfl

/-! ### The polynomial presentation -/

variable {c : ℕ}

/-- The ring map `(A/I)[X_1, …, X_c] → Gr_I(A)` that sends `X_i` to the class of `x_i` in degree
`1`, for elements `x_1, …, x_c` of `I`. -/
noncomputable def polyGradedHom (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I) :
    MvPolynomial (Fin c) (A ⧸ I) →+* gradedRing I :=
  MvPolynomial.eval₂Hom (quotientRingHom I) fun i ↦
    classOfPow I 1 ⟨x i, by rw [pow_one]; exact hx i⟩

/-- A monomial `x^e` of degree `n` in elements of `I` lies in `I ^ n`. -/
private theorem prod_pow_mem_pow_of_sum_eq (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I)
    (e : Fin c →₀ ℕ) {n : ℕ} (hn : ∑ i, e i = n) : ∏ i, x i ^ e i ∈ I ^ n :=
  hn ▸ prod_mem_pow_sum I (fun i ↦ e i) (fun i ↦ x i ^ e i)
    (fun i ↦ Ideal.pow_mem_pow (hx i) _) Finset.univ

/-- `polyGradedHom` sends `a X^e` to the class of `a x^e` in degree `|e|`. -/
theorem polyGradedHom_monomial (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I)
    (e : Fin c →₀ ℕ) (a : A) {n : ℕ} (hn : ∑ i, e i = n)
    (hmem : a * ∏ i, x i ^ e i ∈ I ^ n) :
    polyGradedHom I x hx (MvPolynomial.monomial e (Ideal.Quotient.mk I a))
      = classOfPow I n ⟨a * ∏ i, x i ^ e i, hmem⟩ := by
  classical
  have hone : ∀ i, x i ∈ I ^ 1 := fun i ↦ by rw [pow_one]; exact hx i
  have hpow : ∀ i, x i ^ e i ∈ I ^ e i := fun i ↦ Ideal.pow_mem_pow (hx i) _
  have hmem' := prod_pow_mem_pow_of_sum_eq I x hx e hn
  have hprod : ∏ i, (classOfPow I 1 ⟨x i, hone i⟩) ^ (e i)
      = classOfPow I n ⟨∏ i, x i ^ e i, hmem'⟩ := by
    rw [Finset.prod_congr rfl fun i _ ↦ classOfPow_one_pow I (hone i) (e i) (hpow i)]
    exact prod_classOfPow I (fun i ↦ e i) (fun i ↦ x i ^ e i) hpow Finset.univ n _ hmem' hn rfl
  rw [polyGradedHom, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ fun i ↦ pow_zero _, hprod, quotientRingHom_mk I a (by simp),
    ← classOfPow_mul]
  exact classOfPow_congr I (zero_add n) rfl

/-- The value at `x` of a homogeneous polynomial of degree `n` lies in `I ^ n`, when every `x i`
lies in `I`. -/
theorem eval_mem_pow_of_isHomogeneous (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I) {n : ℕ}
    {P : MvPolynomial (Fin c) A} (hP : P.IsHomogeneous n) : MvPolynomial.eval x P ∈ I ^ n := by
  classical
  rw [MvPolynomial.eval_eq']
  refine Submodule.sum_mem _ fun e he ↦ ?_
  exact Ideal.mul_mem_left _ _ (prod_pow_mem_pow_of_sum_eq I x hx e
    (DCAG.RegularLocalRing.Domain.qrMdeg_eq_of_mem_support hP he))

/-- `polyGradedHom` sends the reduction of a homogeneous polynomial `P` of degree `n` to the class
of `P(x)` in degree `n`. -/
theorem polyGradedHom_map (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I) {n : ℕ}
    {P : MvPolynomial (Fin c) A} (hP : P.IsHomogeneous n) :
    polyGradedHom I x hx (P.map (Ideal.Quotient.mk I))
      = classOfPow I n ⟨MvPolynomial.eval x P, eval_mem_pow_of_isHomogeneous I x hx hP⟩ := by
  classical
  have hterm : ∀ e ∈ P.support, P.coeff e * ∏ i, x i ^ e i ∈ I ^ n := fun e he ↦
    Ideal.mul_mem_left _ _ (prod_pow_mem_pow_of_sum_eq I x hx e
      (DCAG.RegularLocalRing.Domain.qrMdeg_eq_of_mem_support hP he))
  have hsum : (∑ e ∈ P.support.attach,
        (⟨P.coeff e.1 * ∏ i, x i ^ e.1 i, hterm e.1 e.2⟩ : ↥(I ^ n)))
      = ⟨MvPolynomial.eval x P, eval_mem_pow_of_isHomogeneous I x hx hP⟩ := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum,
      Finset.sum_attach P.support fun e ↦ P.coeff e * ∏ i, x i ^ e i]
    exact (MvPolynomial.eval_eq' x P).symm
  calc polyGradedHom I x hx (P.map (Ideal.Quotient.mk I))
      = ∑ e ∈ P.support.attach,
          classOfPow I n ⟨P.coeff e.1 * ∏ i, x i ^ e.1 i, hterm e.1 e.2⟩ := by
        conv_lhs => rw [P.as_sum]
        simp only [map_sum]
        rw [← Finset.sum_attach P.support fun e ↦ polyGradedHom I x hx
          (MvPolynomial.map (Ideal.Quotient.mk I) (MvPolynomial.monomial e (P.coeff e)))]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [MvPolynomial.map_monomial]
        exact polyGradedHom_monomial I x hx e.1 (P.coeff e.1)
          (DCAG.RegularLocalRing.Domain.qrMdeg_eq_of_mem_support hP e.2) (hterm e.1 e.2)
    _ = classOfPow I n (∑ e ∈ P.support.attach,
          ⟨P.coeff e.1 * ∏ i, x i ^ e.1 i, hterm e.1 e.2⟩) := (map_sum (classOfPow I n) _ _).symm
    _ = classOfPow I n ⟨MvPolynomial.eval x P, eval_mem_pow_of_isHomogeneous I x hx hP⟩ := by
        rw [hsum]

/-! ### `polyGradedHom` is a map of graded rings -/

/-- `polyGradedHom` maps a homogeneous polynomial of degree `n` to degree `n`. -/
theorem polyGradedHom_mem_grading (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I) {n : ℕ}
    {p : MvPolynomial (Fin c) (A ⧸ I)} (hp : p.IsHomogeneous n) :
    polyGradedHom I x hx p ∈ grading I n := by
  classical
  have hexp : polyGradedHom I x hx p
      = ∑ e ∈ p.support, polyGradedHom I x hx (MvPolynomial.monomial e (p.coeff e)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hexp]
  refine AddSubgroup.sum_mem _ fun e he ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (p.coeff e)
  rw [← ha, polyGradedHom_monomial I x hx e a
    (DCAG.RegularLocalRing.Domain.qrMdeg_eq_of_mem_support hp he)
    (Ideal.mul_mem_left _ _ (prod_pow_mem_pow_of_sum_eq I x hx e
      (DCAG.RegularLocalRing.Domain.qrMdeg_eq_of_mem_support hp he)))]
  exact of_mem_grading I _

/-- An element of `I^n/I^(n+1)` is the value of `polyGradedHom` on a homogeneous polynomial of
degree `n`, when `x_1, …, x_c` generates `I`. -/
private theorem exists_isHomogeneous_polyGradedHom_eq (I : Ideal A) (x : Fin c → A)
    (hx : ∀ i, x i ∈ I) (hI : Ideal.span (Set.range x) = I) (n : ℕ) (a : piece (M := A) I n) :
    ∃ p : MvPolynomial (Fin c) (A ⧸ I), p.IsHomogeneous n ∧
      polyGradedHom I x hx p = DirectSum.of (fun k ↦ piece (M := A) I k) n a := by
  classical
  induction a using Submodule.Quotient.induction_on with
  | _ z =>
    obtain ⟨P, hPhom, hPev⟩ :=
      (Ideal.mem_span_pow_iff_exists_isHomogeneous x (z : A)).1
        (by rw [hI]; simpa only [ring_power_eq] using z.2)
    refine ⟨P.map (Ideal.Quotient.mk I), hPhom.map _, ?_⟩
    have hz' : (z : A) ∈ I ^ n := by simpa only [ring_power_eq] using z.2
    have hstep : classOfPow I n ⟨MvPolynomial.eval x P,
        eval_mem_pow_of_isHomogeneous I x hx hPhom⟩ = classOfPow I n ⟨(z : A), hz'⟩ :=
      classOfPow_congr I rfl hPev
    exact (polyGradedHom_map I x hx hPhom).trans hstep

/-- If `x_1, …, x_c` generates `I`, the degree `n` part of `Gr_I(A)` consists of the values of
`polyGradedHom` on homogeneous polynomials of degree `n`. -/
theorem mem_grading_iff_exists_isHomogeneous (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I)
    (hI : Ideal.span (Set.range x) = I) (n : ℕ) (y : gradedRing I) :
    y ∈ grading I n ↔
      ∃ p : MvPolynomial (Fin c) (A ⧸ I), p.IsHomogeneous n ∧ polyGradedHom I x hx p = y := by
  classical
  refine ⟨fun hy ↦ ?_, fun ⟨p, hp, hpy⟩ ↦ hpy ▸ polyGradedHom_mem_grading I x hx hp⟩
  obtain ⟨a, rfl⟩ := DCAG.ExternalGrading.mem_summand_iff.1 hy
  exact exists_isHomogeneous_polyGradedHom_eq I x hx hI n a

/-! ### Bijectivity -/

/-- If `x_1, …, x_c` is quasi-regular and generates `I`, then a homogeneous polynomial in the kernel
of `polyGradedHom` vanishes. -/
private theorem eq_zero_of_isHomogeneous_of_polyGradedHom_eq_zero (I : Ideal A) (x : Fin c → A)
    (hx : ∀ i, x i ∈ I) (hI : Ideal.span (Set.range x) = I)
    (hqr : Function.Injective (quasiRegularCanonicalMap (M := A) x))
    {p : MvPolynomial (Fin c) (A ⧸ I)} {m : ℕ} (hp : p.IsHomogeneous m)
    (h : polyGradedHom I x hx p = 0) : p = 0 := by
  obtain ⟨q, rfl⟩ :=
    MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective p
  have hq := MvPolynomial.homogeneousComponent_isHomogeneous m q
  have hqp : (MvPolynomial.homogeneousComponent m q).map (Ideal.Quotient.mk I) =
      q.map (Ideal.Quotient.mk I) := by
    refine (MvPolynomial.ext _ _ fun e ↦ ?_).trans
      ((MvPolynomial.homogeneousComponent_of_mem hp).trans (ite_eq_left rfl))
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent,
      MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map]
    split_ifs <;> simp
  rw [← hqp, polyGradedHom_map I x hx hq] at h
  have h := DirectSum.of_injective (β := fun k ↦ piece (M := A) I k) m (h.trans (map_zero _).symm)
  have hmem : MvPolynomial.eval x (MvPolynomial.homogeneousComponent m q) ∈ Jid x ^ (m + 1) := by
    have h := (Submodule.Quotient.mk_eq_zero _).mp h
    rw [show Jid x = I from hI]
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, ring_power_eq] using h
  rw [← hqp]
  refine MvPolynomial.ext _ _ fun e ↦ ?_
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem]
  exact hI.le (DCAG.RegularLocalRing.Domain.coeff_mem_of_isHomogeneous_of_eval_mem hqr hq hmem e)

/-- If `x_1, …, x_c` is quasi-regular and generates `I`, then `polyGradedHom` is injective. -/
theorem injective_polyGradedHom (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I)
    (hI : Ideal.span (Set.range x) = I)
    (hqr : Function.Injective (quasiRegularCanonicalMap (M := A) x)) :
    Function.Injective (polyGradedHom I x hx) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ ?_
  have hhom (m : ℕ) := MvPolynomial.homogeneousComponent_isHomogeneous m p
  choose y hy using fun m ↦ DCAG.ExternalGrading.mem_summand_iff.1
    (polyGradedHom_mem_grading I x hx (hhom m))
  rw [← MvPolynomial.sum_homogeneousComponent p] at hp ⊢
  refine Finset.sum_eq_zero fun m hm ↦
    eq_zero_of_isHomogeneous_of_polyGradedHom_eq_zero I x hx hI hqr (hhom m) ?_
  have h := congrArg (homogeneousPart (fun k ↦ piece (M := A) I k) m) hp
  rwa [map_sum, map_sum, map_zero, Finset.sum_congr rfl fun j _ ↦ by
      rw [← hy j, homogeneousPart_of (fun k ↦ piece (M := A) I k) m j],
    Finset.sum_ite_eq' _ m, ite_eq_left hm, hy] at h

/-- If `x_1, …, x_c` generates `I`, then `polyGradedHom` is surjective. -/
theorem surjective_polyGradedHom (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I)
    (hI : Ideal.span (Set.range x) = I) : Function.Surjective (polyGradedHom I x hx) := by
  classical
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n a =>
    obtain ⟨p, -, hp⟩ := exists_isHomogeneous_polyGradedHom_eq I x hx hI n a
    exact ⟨p, hp⟩
  | add u v hu hv =>
    obtain ⟨pu, hpu⟩ := hu
    obtain ⟨pv, hpv⟩ := hv
    exact ⟨pu + pv, by rw [map_add, hpu, hpv]⟩

/-- If `x_1, …, x_c` is quasi-regular and generates `I`, then `polyGradedHom` is bijective. -/
theorem bijective_polyGradedHom (I : Ideal A) (x : Fin c → A) (hx : ∀ i, x i ∈ I)
    (hI : Ideal.span (Set.range x) = I)
    (hqr : Function.Injective (quasiRegularCanonicalMap (M := A) x)) :
    Function.Bijective (polyGradedHom I x hx) :=
  ⟨injective_polyGradedHom I x hx hI hqr, surjective_polyGradedHom I x hx hI⟩

end AssociatedGraded

/-! ### Stacks 00NO in its graded-ring form -/

open IsLocalRing
