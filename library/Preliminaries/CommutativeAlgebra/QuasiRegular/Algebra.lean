/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiRegular/Algebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs

/-!
# The quasi-regularity map on a polynomial ring

For `f : Fin c → R` and `J = (f₀, …, f_{c-1})`, this is `quasiRegularCanonicalMap` with source
`(R/J)[T]` in place of `(R/J)[T] ⊗ R/JR`.

## Main definitions

* `associatedGradedMap f`: the map `(R/J)[T] → ⨁_d J^d/J^{d+1}`, `T^e ↦ f^e`.
* `associatedGradedIdeal f`: its kernel.
* `gradedQuotEquiv f`: the isomorphism `(R/J)[T] / associatedGradedIdeal f ≃+ ⨁_d J^d/J^{d+1}`.
* `gradedPartOn f p S d`: the part `∑_{e ∈ S, |e| = d} f^e · (coeff e p)` of degree `d`.

## Main results

* `associatedGradedMap_surjective`: the map is surjective.
* `associatedGradedMap_map_eq_zero_iff`: the map kills the reduction of `p` if and only if the part
  of degree `d` lies in `J^{d+1}` for all `d`.
-/

@[expose] public section

namespace DCAG.RingTheory.QuasiRegular

variable {R : Type*} [CommRing R] {c : ℕ}

section Map

/-- The class of `1` in `R/JR`. -/
noncomputable def quotOne (f : Fin c → R) : qrMbar R f := Submodule.Quotient.mk 1

/-- The `R/J`-linear map `(R/J)[T₀, …, T_{c-1}] → ⨁_d J^d/J^{d+1}` that sends `a T^e` to the class
of `a f^e` in degree `|e|`. -/
noncomputable def associatedGradedMap (f : Fin c → R) :
    MvPolynomial (Fin c) (qrRbar f) →ₗ[qrRbar f] Target R f :=
  (quasiRegularCanonicalMap (M := R) f).comp
    ((TensorProduct.mk (qrRbar f) _ _).flip
      ((Submodule.quotEquivOfEq (Jid f : Submodule R R)
        (Jid f • (⊤ : Submodule R R)) (by simp) : qrRbar f →ₗ[R] qrMbar R f) 1))

/-- `associatedGradedMap f q` is the image of `q ⊗ 1` under `quasiRegularCanonicalMap f`. -/
theorem associatedGradedMap_apply (f : Fin c → R) (q : MvPolynomial (Fin c) (qrRbar f)) :
    associatedGradedMap f q
      = quasiRegularCanonicalMap f (q ⊗ₜ[qrRbar f] quotOne f) := by
  have h : ((Submodule.quotEquivOfEq (Jid f : Submodule R R)
      (Jid f • (⊤ : Submodule R R)) (by simp) : qrRbar f →ₗ[R] qrMbar R f) 1) = quotOne f :=
    Submodule.quotEquivOfEq_mk _ _ _ _
  rw [associatedGradedMap]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, h]

/-- The scalar `a mod J` acts on the class of `1` in `R/JR` as the class of `a`. -/
theorem smul_quotOne (f : Fin c → R) (a : R) :
    (Ideal.Quotient.mk (Jid f) a) • (quotOne f) = (Submodule.Quotient.mk a : qrMbar R f) := by
  have h1 : (Ideal.Quotient.mk (Jid f) a) = a • (1 : qrRbar f) := by
    simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  rw [quotOne, h1, smul_assoc, one_smul]
  exact (Submodule.Quotient.mk_smul (Jid f • (⊤ : Submodule R R)) a (1 : R)).symm.trans
    (congrArg Submodule.Quotient.mk (by simp))

/-- The monomial `a T^e` goes to the class of `a f^e` in degree `|e|`. -/
theorem associatedGradedMap_monomial (f : Fin c → R) (e : Fin c →₀ ℕ) (a : R) :
    associatedGradedMap f (MvPolynomial.monomial e (Ideal.Quotient.mk (Jid f) a))
      = imgTargetLin f e a := by
  have hmono : (MvPolynomial.monomial e) ((Ideal.Quotient.mk (Jid f)) a)
      = ((Ideal.Quotient.mk (Jid f)) a) • (MvPolynomial.monomial e) (1 : qrRbar f) := by
    rw [MvPolynomial.smul_monomial]
    exact congrArg (MvPolynomial.monomial e) (by simp)
  rw [associatedGradedMap_apply, hmono, TensorProduct.smul_tmul, smul_quotOne,
    show (MvPolynomial.monomial e) (1 : qrRbar f) ⊗ₜ[qrRbar f]
      (Submodule.Quotient.mk a : qrMbar R f) = srcMono f e a from rfl,
    canonicalMap_srcMono]

/-- The variable `T i` goes to the class of `f i` in degree one. -/
theorem associatedGradedMap_X (f : Fin c → R) (i : Fin c) :
    associatedGradedMap f (MvPolynomial.X i)
      = imgTargetLin f (Finsupp.single i 1) (1 : R) := by
  rw [show (MvPolynomial.X i : MvPolynomial (Fin c) (qrRbar f))
      = MvPolynomial.monomial (Finsupp.single i 1) (Ideal.Quotient.mk (Jid f) (1 : R)) by
    rw [map_one]; rfl, associatedGradedMap_monomial]

/-- The map `associatedGradedMap f` is linear over `(R/J)[T]`. -/
theorem associatedGradedMap_mul (f : Fin c → R) (p q : MvPolynomial (Fin c) (qrRbar f)) :
    associatedGradedMap f (p * q) = p • associatedGradedMap f q := by
  have hpq : (p * q) ⊗ₜ[qrRbar f] quotOne f = p • (q ⊗ₜ[qrRbar f] quotOne f) :=
    (TensorProduct.smul_tmul' p q (quotOne f)).symm
  rw [associatedGradedMap_apply, associatedGradedMap_apply, hpq,
    canonicalMap_MvPolynomial_linear]

/-- The map `(R/J)[T] → ⨁_d J^d/J^{d+1}`, as a homomorphism of `(R/J)[T]`-modules. -/
noncomputable def associatedGradedLin (f : Fin c → R) :
    MvPolynomial (Fin c) (qrRbar f) →ₗ[MvPolynomial (Fin c) (qrRbar f)] Target R f where
  toFun := associatedGradedMap f
  map_add' := map_add _
  map_smul' p q := by rw [smul_eq_mul, associatedGradedMap_mul]; rfl

/-- The underlying function of `associatedGradedLin f` is `associatedGradedMap f`. -/
@[simp]
theorem associatedGradedLin_apply (f : Fin c → R) (q : MvPolynomial (Fin c) (qrRbar f)) :
    associatedGradedLin f q = associatedGradedMap f q := rfl

/-- The kernel of the quasi-regularity map, an ideal of `(R/J)[T]`. -/
noncomputable def associatedGradedIdeal (f : Fin c → R) :
    Ideal (MvPolynomial (Fin c) (qrRbar f)) :=
  LinearMap.ker (associatedGradedLin f)

/-- A polynomial lies in `associatedGradedIdeal f` if and only if `associatedGradedMap f` vanishes
on it. -/
theorem mem_associatedGradedIdeal {f : Fin c → R} {q : MvPolynomial (Fin c) (qrRbar f)} :
    q ∈ associatedGradedIdeal f ↔ associatedGradedMap f q = 0 := Iff.rfl

/-- Every element of `(R/J)[T] ⊗ R/JR` is of the form `q ⊗ 1`. -/
theorem exists_tmul_quotOne (f : Fin c → R) (s : Source R f) :
    ∃ q : MvPolynomial (Fin c) (qrRbar f), q ⊗ₜ[qrRbar f] quotOne f = s := by
  induction s using TensorProduct.inductionOn with
  | tmul q m =>
    induction m using Submodule.Quotient.induction_on with
    | H a =>
      exact ⟨(Ideal.Quotient.mk (Jid f) a) • q, by
        rw [TensorProduct.smul_tmul, smul_quotOne]⟩
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨q₁, hq₁⟩ := h₁
    obtain ⟨q₂, hq₂⟩ := h₂
    exact ⟨q₁ + q₂, by rw [TensorProduct.add_tmul, hq₁, hq₂]⟩

/-- The map `(R/J)[T] → ⨁_d J^d/J^{d+1}` is surjective. -/
theorem associatedGradedMap_surjective (f : Fin c → R) :
    Function.Surjective (associatedGradedMap f) := by
  intro t
  obtain ⟨s, hs⟩ := quasiRegularCanonicalMap_surjective (M := R) f t
  obtain ⟨q, hq⟩ := exists_tmul_quotOne f s
  exact ⟨q, by rw [associatedGradedMap_apply, hq, hs]⟩

/-- The associated graded module is the quotient of `(R/J)[T]` by the kernel of the quasi-regularity
map. -/
noncomputable def gradedQuotEquiv (f : Fin c → R) :
    (MvPolynomial (Fin c) (qrRbar f) ⧸ associatedGradedIdeal f) ≃+ Target R f :=
  (LinearMap.quotKerEquivOfSurjective (associatedGradedLin f)
    (associatedGradedMap_surjective f)).toAddEquiv

/-- The class of `q` goes under `gradedQuotEquiv f` to `associatedGradedMap f q`. -/
@[simp]
theorem gradedQuotEquiv_mk (f : Fin c → R) (q : MvPolynomial (Fin c) (qrRbar f)) :
    gradedQuotEquiv f (Ideal.Quotient.mk (associatedGradedIdeal f) q)
      = associatedGradedMap f q := rfl

end Map

section Graded

/-- The class in degree `d` of an element of `J^d`. -/
noncomputable def gradedClass (f : Fin c → R) (d : ℕ) (a : JpowM R f d) : Target R f :=
  DirectSum.lof R ℕ (fun n ↦ Tcomp R f n) d (Submodule.Quotient.mk a)

/-- `JpowM R f n` is the ideal `J^n`. -/
theorem JpowM_self (f : Fin c → R) (n : ℕ) : JpowM R f n = (Jid f ^ n : Ideal R) := by
  unfold JpowM; simp

/-- The degree-`d` class is additive. -/
theorem gradedClass_add (f : Fin c → R) (d : ℕ) (a b : JpowM R f d) :
    gradedClass f d (a + b) = gradedClass f d a + gradedClass f d b := by
  rw [gradedClass, gradedClass, gradedClass, Submodule.Quotient.mk_add, map_add]

/-- The class of `a` in degree `d` vanishes if and only if `a` is zero in `Tcomp R f d`. -/
private theorem gradedClass_eq_zero_iff_mk (f : Fin c → R) (d : ℕ) (a : JpowM R f d) :
    gradedClass f d a = 0 ↔ (Submodule.Quotient.mk a : Tcomp R f d) = 0 := by
  rw [gradedClass, ← map_zero (DirectSum.lof R ℕ (fun n ↦ Tcomp R f n) d)]
  exact (DirectSum.of_injective (β := fun n ↦ Tcomp R f n) d).eq_iff

/-- The class of `a ∈ J^d` in degree `d` vanishes if and only if `a ∈ J^{d+1}`. -/
theorem gradedClass_eq_zero_iff {f : Fin c → R} {d : ℕ} {a : JpowM R f d} :
    gradedClass f d a = 0 ↔ (a : R) ∈ (Jid f ^ (d + 1) : Ideal R) := by
  rw [gradedClass_eq_zero_iff_mk, Submodule.Quotient.mk_eq_zero]
  change a ∈ Tsub R f d ↔ _
  rw [Tsub, Submodule.mem_comap, Submodule.coe_subtype, JpowM_self]

/-- The degree-`d` class of a finite sum is the sum of the degree-`d` classes. -/
theorem gradedClass_sum {f : Fin c → R} {d : ℕ} {ι : Type*} (S : Finset ι)
    (a : ι → JpowM R f d) :
    gradedClass f d (∑ i ∈ S, a i) = ∑ i ∈ S, gradedClass f d (a i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [gradedClass]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, gradedClass_add, ih]

/-- If a sum of classes in different degrees vanishes, then so does each class. -/
theorem gradedClass_eq_zero_of_sum_eq_zero {f : Fin c → R} {T : Finset ℕ}
    (w : (d : ℕ) → JpowM R f d) (h : ∑ d ∈ T, gradedClass f d (w d) = 0)
    {d : ℕ} (hd : d ∈ T) : gradedClass f d (w d) = 0 := by
  classical
  have h0 := congrArg (DirectSum.component R ℕ (fun n ↦ Tcomp R f n) d) h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem d hd (fun d' _ hne ↦ by
    simp only [gradedClass, DirectSum.component.of, hne, dite_false]), gradedClass,
    DirectSum.component.lof_self] at h0
  exact (gradedClass_eq_zero_iff_mk f d _).mpr h0

/-- The element `imgTargetLin f e a` is the class of `f^e a` in degree `|e|`. -/
theorem imgTargetLin_eq_gradedClass (f : Fin c → R) (e : Fin c →₀ ℕ) (a : R) :
    imgTargetLin f e a
      = gradedClass f (qrMdeg e) ⟨fpow f e * a, by
          rw [← smul_eq_mul]; exact fpow_smul_mem f e a⟩ := rfl

/-- The contribution of the monomial of exponent `e` to the part of degree `d`, as an element of
`J^d`. -/
noncomputable def gradedTerm (f : Fin c → R) (p : MvPolynomial (Fin c) R) (d : ℕ)
    (e : Fin c →₀ ℕ) : JpowM R f d :=
  if h : qrMdeg e = d then
    ⟨fpow f e * p.coeff e, by
      rw [← h, ← smul_eq_mul]; exact fpow_smul_mem f e _⟩
  else 0

/-- In degree `|e|`, the contribution of the monomial indexed by `e` is `f^e · (coeff e p)`. -/
theorem gradedTerm_of_eq (f : Fin c → R) (p : MvPolynomial (Fin c) R) (e : Fin c →₀ ℕ) :
    gradedTerm f p (qrMdeg e) e
      = ⟨fpow f e * p.coeff e, by rw [← smul_eq_mul]; exact fpow_smul_mem f e _⟩ := by
  rw [gradedTerm, dite_eq_left rfl]

/-- The part of degree `d` of a polynomial `p` evaluated at `f`, as an element of `J^d`. Here `S` is
a finite set of exponents that contains the support of `p`. -/
noncomputable def gradedPartSub (f : Fin c → R) (p : MvPolynomial (Fin c) R)
    (S : Finset (Fin c →₀ ℕ)) (d : ℕ) : JpowM R f d :=
  ∑ e ∈ S with qrMdeg e = d, gradedTerm f p d e

/-- The part `∑_{e ∈ S, |e| = d} f^e · (coeff e p)` of degree `d` of a polynomial `p` evaluated at
`f`. -/
noncomputable def gradedPartOn (f : Fin c → R) (p : MvPolynomial (Fin c) R)
    (S : Finset (Fin c →₀ ℕ)) (d : ℕ) : R := (gradedPartSub f p S d : R)

/-- The degree-`d` part is the sum `∑_{e ∈ S, |e| = d} f^e · (coeff e p)`. -/
theorem gradedPartOn_eq_sum (f : Fin c → R) (p : MvPolynomial (Fin c) R)
    (S : Finset (Fin c →₀ ℕ)) (d : ℕ) :
    gradedPartOn f p S d = ∑ e ∈ S with qrMdeg e = d, fpow f e * p.coeff e := by
  rw [gradedPartOn, gradedPartSub, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [gradedTerm, dite_eq_left (Finset.mem_filter.mp he).2]

/-- The quasi-regularity map sends the reduction of a polynomial `p` over `R` modulo `J` to the sum
of the classes of its parts `∑_{|e| = d} f^e · (coeff e p)`. -/
private theorem associatedGradedMap_map_eq_sum (f : Fin c → R) (p : MvPolynomial (Fin c) R)
    (S : Finset (Fin c →₀ ℕ)) (hS : p.support ⊆ S) :
    associatedGradedMap f (MvPolynomial.map (Ideal.Quotient.mk (Jid f)) p) =
      ∑ d ∈ S.image qrMdeg, gradedClass f d (gradedPartSub f p S d) := by
  classical
  have hsum : MvPolynomial.map (Ideal.Quotient.mk (Jid f)) p =
      ∑ e ∈ S, MvPolynomial.monomial e (Ideal.Quotient.mk (Jid f) (p.coeff e)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum, Finset.sum_subset hS]
    · exact Finset.sum_congr rfl fun e _ ↦ MvPolynomial.map_monomial _ _ _
    · intro e _ he
      rw [MvPolynomial.map_monomial, MvPolynomial.notMem_support_iff.mp he, map_zero,
        MvPolynomial.monomial_zero]
  rw [hsum, map_sum,
    Finset.sum_congr rfl (fun e _ ↦ associatedGradedMap_monomial f e _),
    Finset.sum_congr rfl (fun e (_ : e ∈ S) ↦ by
      rw [imgTargetLin_eq_gradedClass f e (p.coeff e), ← gradedTerm_of_eq f p e]),
    ← Finset.sum_fiberwise_of_maps_to fun e he ↦ Finset.mem_image_of_mem qrMdeg he]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [gradedPartSub, gradedClass_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨-, rfl⟩ := Finset.mem_filter.mp he
  rfl

/-- The quasi-regularity map kills the reduction of a polynomial `p` over `R` modulo `J` if and only
if `∑_{|e| = d} f^e · (coeff e p)` lies in `J^{d+1}` for all `d`. -/
theorem associatedGradedMap_map_eq_zero_iff (f : Fin c → R) (p : MvPolynomial (Fin c) R)
    (S : Finset (Fin c →₀ ℕ)) (hS : p.support ⊆ S) :
    associatedGradedMap f (MvPolynomial.map (Ideal.Quotient.mk (Jid f)) p) = 0
      ↔ ∀ d, gradedPartOn f p S d ∈ (Jid f ^ (d + 1) : Ideal R) := by
  classical
  rw [associatedGradedMap_map_eq_sum f p S hS]
  refine ⟨fun h d ↦ ?_, fun h ↦ Finset.sum_eq_zero fun d _ ↦ gradedClass_eq_zero_iff.mpr (h d)⟩
  by_cases hdT : d ∈ S.image qrMdeg
  · exact gradedClass_eq_zero_iff.mp
      (gradedClass_eq_zero_of_sum_eq_zero (gradedPartSub f p S) h hdT)
  · rw [gradedPartOn_eq_sum, Finset.sum_eq_zero]
    · exact Submodule.zero_mem _
    · intro e he
      obtain ⟨heS, rfl⟩ := Finset.mem_filter.mp he
      exact absurd (Finset.mem_image_of_mem _ heS) hdT

end Graded

end DCAG.RingTheory.QuasiRegular
