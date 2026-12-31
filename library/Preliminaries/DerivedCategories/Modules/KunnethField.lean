/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.WeilDeRham.KunnethFieldCohomology
public import Mathlib.RingTheory.LaurentSeries
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorProductIsLE

/-!
# The Künneth formula over a field and cancellation in the derived category

Let $K$ be a field and let $P$ and $Q$ be complexes of $K$-vector spaces which are bounded above and
have cohomology of finite dimension.  This file proves
$\dim H^n(P \otimes^{\mathbf{L}} Q) = \sum_{i + j = n} \dim H^i(P) \dim H^j(Q)$ and deduces, by
comparing formal Laurent series, that $P \otimes^{\mathbf{L}} Q \cong P[d]$ and $P \neq 0$ imply
$Q \cong K[d]$.

## Main definitions

* `DerivedCategory.poincareSeries`: the formal Laurent series $\sum_n \dim H^{-n}(P)\, t^n$.

## Main results

* `DerivedCategory.finrank_homology_derivedTensor`: the Künneth formula, for dimensions.
* `DerivedCategory.poincareSeries_derivedTensor`: the Poincaré series of a derived tensor product is
  the product of the Poincaré series.
* `DerivedCategory.finrank_homology_of_derivedTensor_iso_shift`: cancellation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedTensor
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DerivedCategory

/-- If all but finitely many summands of a direct sum of finite-dimensional vector spaces vanish,
then its dimension is the sum of the dimensions of the others. -/
theorem _root_.DirectSum.finrank_eq_sum_of_subsingleton {K ι : Type*} [Field K]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, Module.Finite K (M i)]
    (s : Finset ι) (h : ∀ i ∉ s, Subsingleton (M i)) :
    Module.Finite K (DirectSum ι M) ∧
      Module.finrank K (DirectSum ι M) = ∑ i ∈ s, Module.finrank K (M i) := by
  classical
  let f : DirectSum ι M →ₗ[K] ∀ i : s, M i := LinearMap.pi fun i ↦ DirectSum.component K ι M i
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ DFinsupp.ext fun i ↦ ?_, fun y ↦ ⟨DirectSum.mk M s y, funext fun i ↦ ?_⟩⟩
    · by_cases hi : i ∈ s
      · exact congrFun hxy ⟨i, hi⟩
      · have := h i hi
        exact Subsingleton.elim _ _
    · exact DirectSum.mk_apply_of_mem i.2
  let e := LinearEquiv.ofBijective f hf
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_coe_sort s fun i ↦ Module.finrank K (M i)]

section Field

variable {K : Type u} [Field K]

/-- **The Künneth formula over a field**, for dimensions: for $X$ and $Y$ in $D(K)$, concentrated in
degrees $\le a$ and $\le b$ and with finite-dimensional cohomology,
$\dim H^n(X \otimes^{\mathbf{L}} Y) = \sum_{i = n - b}^{a} \dim H^i(X) \dim H^{n - i}(Y)$.  The
formula itself is AxiomMath's `DCAG.WeilDeRham.bijective_kunnethSum`. -/
theorem finrank_homology_derivedTensor (X Y : DerivedCat K) (a b n : ℤ) (hX : X.IsLE a)
    (hY : Y.IsLE b)
    (hXf : ∀ i, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) i).obj X))
    (hYf : ∀ i, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) i).obj Y)) :
    Module.Finite K ((homologyFunctor (ModuleCat.{u} K) n).obj
      (((canonicalDerivedTensorProductFunctor K).obj X).obj Y)) ∧
    Module.finrank K ((homologyFunctor (ModuleCat.{u} K) n).obj
      (((canonicalDerivedTensorProductFunctor K).obj X).obj Y)) =
      ∑ i ∈ Finset.Icc (n - b) a, Module.finrank K ((homologyFunctor (ModuleCat.{u} K) i).obj X) *
        Module.finrank K ((homologyFunctor (ModuleCat.{u} K) (n - i)).obj Y) := by
  let ι := {ij : ℤ × ℤ // ij.1 + ij.2 = n}
  let M (ij : ι) := TensorProduct K ((homologyFunctor (ModuleCat.{u} K) ij.1.1).obj X)
    ((homologyFunctor (ModuleCat.{u} K) ij.1.2).obj Y)
  let g : ℤ ↪ ι := ⟨fun i ↦ ⟨(i, n - i), by lia⟩, fun i j h ↦ congrArg (fun q : ι ↦ q.1.1) h⟩
  let e := LinearEquiv.ofBijective _ (DCAG.WeilDeRham.bijective_kunnethSum X Y n)
  obtain ⟨h₁, h₂⟩ := DirectSum.finrank_eq_sum_of_subsingleton (K := K) M
    ((Finset.Icc (n - b) a).map g) fun ij hij ↦ by
      by_cases h : ij.1.1 ≤ a
      · have := ModuleCat.subsingleton_of_isZero (isZero_of_isLE Y b ij.1.2 (by
          by_contra hlt
          exact hij (Finset.mem_map.2 ⟨ij.1.1, Finset.mem_Icc.2 ⟨by have := ij.2; lia, h⟩,
            Subtype.ext (Prod.ext rfl
              (show n - ij.1.1 = ij.1.2 by have := ij.2; lia))⟩)))
        infer_instance
      · have := ModuleCat.subsingleton_of_isZero (isZero_of_isLE X a ij.1.1 (by lia))
        infer_instance
  refine ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans (h₂.trans ?_)⟩
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ Module.finrank_tensorProduct

/-- The **Poincaré series** $\sum_n \dim H^{-n}(X)\, t^n$ of an object $X$ of $D(K)$ which is
concentrated in degrees $\le a$. -/
noncomputable def poincareSeries (X : DerivedCat K) (a : ℤ) (hX : X.IsLE a) : LaurentSeries ℤ :=
  HahnSeries.ofSuppBddBelow
    (fun n ↦ (Module.finrank K ((homologyFunctor (ModuleCat.{u} K) (-n)).obj X) : ℤ))
    ⟨-a, fun n hn ↦ by
      by_contra h
      have := ModuleCat.subsingleton_of_isZero (isZero_of_isLE X a (-n) (by lia))
      exact hn (by simp [Module.finrank_zero_of_subsingleton])⟩

@[simp]
theorem coeff_poincareSeries (X : DerivedCat K) (a : ℤ) (hX : X.IsLE a) (n : ℤ) :
    (poincareSeries X a hX).coeff n =
      Module.finrank K ((homologyFunctor (ModuleCat.{u} K) (-n)).obj X) := rfl

/-- The Poincaré series of a complex with cohomology in degrees at most `a` has no term below
$t^{-a}$. -/
private theorem neg_le_of_mem_support_poincareSeries (X : DerivedCat K) (a : ℤ) (hX : X.IsLE a)
    {i : ℤ} (h : i ∈ (poincareSeries X a hX).support) : -a ≤ i := by
  by_contra hlt
  have := ModuleCat.subsingleton_of_isZero (isZero_of_isLE X a (-i) (by lia))
  exact h (by simp [Module.finrank_zero_of_subsingleton])

/-- The Poincaré series of $X \otimes^{\mathbf{L}} Y$ is the product of those of $X$ and $Y$. -/
theorem poincareSeries_derivedTensor (X Y : DerivedCat K) (a b : ℤ) (hX : X.IsLE a) (hY : Y.IsLE b)
    (hXf : ∀ i, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) i).obj X))
    (hYf : ∀ i, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) i).obj Y)) :
    poincareSeries (((canonicalDerivedTensorProductFunctor K).obj X).obj Y) (a + b)
        (isLE_tensor (canonicalDerivedTensorProduct K) X Y a b) =
      poincareSeries X a hX * poincareSeries Y b hY := by
  ext n
  rw [coeff_poincareSeries, (finrank_homology_derivedTensor X Y a b (-n) hX hY hXf hYf).2,
    HahnSeries.coeff_mul]
  push_cast
  symm
  refine Finset.sum_bij_ne_zero (fun ij _ _ ↦ -ij.1) ?_ ?_ ?_ ?_
  · intro ij h h0
    rw [Finset.mem_antidiagonal] at h
    have h₁ := neg_le_of_mem_support_poincareSeries X a hX h.1
    have h₂ := neg_le_of_mem_support_poincareSeries Y b hY h.2.1
    rw [Finset.mem_Icc]
    lia
  · intro ij h _ ij' h' _ he
    rw [Finset.mem_antidiagonal] at h h'
    exact Prod.ext (by lia) (by lia)
  · intro i _ h0
    obtain ⟨i, rfl⟩ : ∃ j, i = -j := ⟨-i, (neg_neg i).symm⟩
    rw [show -n - -i = -(n - i) by lia] at h0
    refine ⟨(i, n - i), Finset.mem_antidiagonal.2 ⟨?_, ?_, by lia⟩, ?_, rfl⟩
    · simpa only [HahnSeries.mem_support, coeff_poincareSeries] using left_ne_zero_of_mul h0
    · simpa only [HahnSeries.mem_support, coeff_poincareSeries] using right_ne_zero_of_mul h0
    · simpa only [coeff_poincareSeries] using h0
  · intro ij h _
    rw [Finset.mem_antidiagonal] at h
    rw [coeff_poincareSeries, coeff_poincareSeries, show -n - -ij.1 = -ij.2 by lia]

/-- **Cancellation**: let $P \neq 0$ and $Q$ be objects of $D(K)$ which are bounded above and have
finite-dimensional cohomology.  If $P \otimes^{\mathbf{L}} Q \cong P[d]$, then $H^{-d}(Q)$ has
dimension one and the other cohomology of $Q$ vanishes.

The Poincaré series satisfy $p_P\, p_Q = t^d p_P$ in the domain $\mathbb{Z}((t))$, and
$p_P \neq 0$. -/
theorem finrank_homology_of_derivedTensor_iso_shift (P Q : DerivedCat K) (a b d : ℤ) (hP : P.IsLE a)
    (hQ : Q.IsLE b) (hPf : ∀ i, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) i).obj P))
    (hQf : ∀ i, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) i).obj Q)) (h0 : ¬ IsZero P)
    (e : ((canonicalDerivedTensorProductFunctor K).obj P).obj Q ≅ P⟦d⟧) (i : ℤ) :
    Module.finrank K ((homologyFunctor (ModuleCat.{u} K) i).obj Q) = if i = -d then 1 else 0 := by
  have hne : poincareSeries P a hP ≠ 0 := by
    intro h
    refine h0 ((DerivedCategory.isZero_iff_forall_isZero_homology P).2 fun j ↦ ?_)
    have := hPf j
    have hj := congrArg (fun s : LaurentSeries ℤ ↦ s.coeff (-j)) h
    simp only [coeff_poincareSeries, HahnSeries.coeff_zero, Nat.cast_eq_zero] at hj
    have := Module.finrank_zero_iff.1 ((congrArg (fun l ↦ Module.finrank K
      ((homologyFunctor (ModuleCat.{u} K) l).obj P)) (neg_neg j)).symm.trans hj)
    exact ModuleCat.isZero_of_subsingleton _
  have hs : poincareSeries P a hP * poincareSeries Q b hQ =
      poincareSeries P a hP * HahnSeries.single d 1 := by
    rw [← poincareSeries_derivedTensor P Q a b hP hQ hPf hQf]
    ext n
    let e' : (homologyFunctor (ModuleCat.{u} K) (-n)).obj
        (((canonicalDerivedTensorProductFunctor K).obj P).obj Q) ≅
        (homologyFunctor (ModuleCat.{u} K) (-(n - d))).obj P :=
      (homologyFunctor (ModuleCat.{u} K) (-n)).mapIso e ≪≫
      ((homologyFunctor (ModuleCat.{u} K) 0).shiftIso d (-n) (-(n - d)) (by lia)).app P
    have h := HahnSeries.coeff_mul_single_add (r := (1 : ℤ)) (x := poincareSeries P a hP)
      (a := n - d) (b := d)
    rw [sub_add_cancel, mul_one] at h
    rw [h, coeff_poincareSeries, coeff_poincareSeries, e'.toLinearEquiv.finrank_eq]
  have h := congrArg (fun s : LaurentSeries ℤ ↦ s.coeff (-i)) (mul_left_cancel₀ hne hs)
  rw [coeff_poincareSeries, neg_neg, HahnSeries.coeff_single] at h
  split_ifs at h ⊢ <;> first | exact_mod_cast h | lia

/-- Under the hypotheses of `DerivedCategory.finrank_homology_of_derivedTensor_iso_shift`, the
object $Q$ is isomorphic to $K[d]$. -/
theorem nonempty_iso_single_of_derivedTensor_iso_shift (P Q : DerivedCat K) (a b d : ℤ)
    (hP : P.IsLE a)
    (hQ : Q.IsLE b) (hPf : ∀ i, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) i).obj P))
    (hQf : ∀ i, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) i).obj Q)) (h0 : ¬ IsZero P)
    (e : ((canonicalDerivedTensorProductFunctor K).obj P).obj Q ≅ P⟦d⟧) :
    Nonempty (Q ≅ (singleFunctor (ModuleCat.{u} K) (-d)).obj (ModuleCat.of K K)) := by
  have h := finrank_homology_of_derivedTensor_iso_shift P Q a b d hP hQ hPf hQf h0 e
  have hz (i : ℤ) (hi : i ≠ -d) : IsZero ((homologyFunctor (ModuleCat.{u} K) i).obj Q) := by
    have := hQf i
    have := Module.finrank_zero_iff.1 ((h i).trans (ite_eq_right hi))
    exact ModuleCat.isZero_of_subsingleton _
  have : Q.IsLE (-d) := (isLE_iff Q (-d)).2 fun i hi ↦ hz i hi.ne'
  have : Q.IsGE (-d) := (isGE_iff Q (-d)).2 fun i hi ↦ hz i hi.ne
  obtain ⟨V, ⟨e₁⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Q (-d)
  let e₂ : (homologyFunctor (ModuleCat.{u} K) (-d)).obj Q ≅ V :=
    (homologyFunctor (ModuleCat.{u} K) (-d)).mapIso e₁ ≪≫
      (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} K) (-d)).app V
  have hV : Module.finrank K V = 1 :=
    e₂.toLinearEquiv.finrank_eq.symm.trans ((h (-d)).trans (ite_eq_left rfl))
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  exact ⟨e₁ ≪≫ (singleFunctor (ModuleCat.{u} K) (-d)).mapIso
    (LinearEquiv.ofFinrankEq V K (hV.trans (Module.finrank_self K).symm)).toModuleIso⟩

end Field

end DerivedCategory
