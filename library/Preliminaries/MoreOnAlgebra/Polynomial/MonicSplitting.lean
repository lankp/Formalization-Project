/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Polynomial/MonicSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.RingTheory.AdjoinRoot

/-!
# Finite algebras and split polynomials

A family of monic polynomials over a ring splits after a finite free extension of the ring. So every
finite algebra becomes, after such an extension, a quotient of a polynomial ring modulo one split
polynomial in each variable.

## Main results

* `exists_finite_free_extension_quotient_split_polynomials`: the statement on finite algebras.

## References

* [Stacks Project, Tag 0531](https://stacks.math.columbia.edu/tag/0531)
* [Stacks Project, Tag 052Y](https://stacks.math.columbia.edu/tag/052Y)
-/

@[expose] public section

universe u v

open scoped TensorProduct

/-- Finitely many monic polynomials over a nonzero ring split over a nonzero finite free extension.
-/
private theorem exists_splits_map_fin {R : Type u} [CommRing R] [Nontrivial R]
    {n : ℕ} (P : Fin n → Polynomial R) (hP : ∀ i, (P i).Monic) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S)
      (_ : Module.Finite R S) (_ : Module.Free R S) (_ : Nontrivial S),
      ∀ i, ((P i).map (algebraMap R S)).Splits := by
  induction n generalizing R with
  | zero => exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨A, _, _, _, _, _, hA⟩ := (hP 0).exists_splits_map
    let Q : Fin n → Polynomial A := fun i ↦ (P i.succ).map (algebraMap R A)
    have hQ (i : Fin n) : (Q i).Monic := (hP i.succ).map (algebraMap R A)
    obtain ⟨B, _, _, _, _, _, hB⟩ := ih Q hQ
    let : Algebra R B := (algebraMap A B).comp (algebraMap R A) |>.toAlgebra
    have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
    refine ⟨B, inferInstance, inferInstance, Module.Finite.trans A B,
      Module.Free.trans (R := R) (S := A) (M := B), inferInstance, ?_⟩
    have hmap (p : Polynomial R) : (p.map (algebraMap R A)).map (algebraMap A B) =
        p.map (algebraMap R B) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [← hmap]
      exact hA.map _
    · rw [← hmap]
      exact hB j

/-- Let `P = ∏ (T - a)`, where `a` runs through a multiset `s`, and let `P (y i) = 0`. Then the
evaluation at `y` kills `∏ (T_i - a)`. -/
private theorem aeval_prod_X_sub_C_eq_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {P : Polynomial R} {s : Multiset R}
    (hP : P = (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod)
    {n : ℕ} (y : Fin n → A) (i : Fin n) (hy : Polynomial.aeval (y i) P = 0) :
    MvPolynomial.aeval y (∏ j : Fin s.toList.length,
      (MvPolynomial.X i - MvPolynomial.C s.toList[j])) = 0 := by
  have h : ∏ j : Fin s.toList.length, (MvPolynomial.X i - MvPolynomial.C s.toList[j]) =
      P.toMvPolynomial i := by
    rw [hP]
    simp only [map_multiset_prod, Multiset.map_map, Function.comp_apply, map_sub,
      Polynomial.toMvPolynomial_X, Polynomial.toMvPolynomial_C]
    rw [← Multiset.prod_toList]
    simpa using (Fin.prod_univ_fun_getElem s.toList fun a ↦ MvPolynomial.X i - MvPolynomial.C a)
  rw [h, MvPolynomial.aeval_toMvPolynomial, hy]

/-- If the `x i` generate the `R`-module `S`, then the `x i ⊗ 1` generate the `R'`-algebra `S ⊗ R'`.
-/
private theorem surjective_aeval_tmul_one {R S R' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing R'] [Algebra R R'] {n : ℕ} {x : Fin n → S}
    (hx : Submodule.span R (Set.range x) = ⊤) :
    letI : Algebra R' (S ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
    Function.Surjective (MvPolynomial.aeval (R := R') fun i ↦ x i ⊗ₜ[R] (1 : R')) := by
  let : Algebra R' (S ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
  set g : MvPolynomial (Fin n) R' →ₐ[R'] S ⊗[R] R' :=
    MvPolynomial.aeval fun i ↦ x i ⊗ₜ[R] (1 : R') with hg
  have hC (r : R') (b : S) : algebraMap R' (S ⊗[R] R') r * (b ⊗ₜ[R] (1 : R')) = b ⊗ₜ[R] r := by
    rw [Algebra.TensorProduct.algebraMap_eq_includeRight]
    exact (Algebra.TensorProduct.tmul_mul_tmul 1 b r 1).trans (by simp)
  have hs (s : S) : ∃ q, g q = s ⊗ₜ[R] (1 : R') := by
    refine Submodule.span_induction (p := fun s _ ↦ ∃ q, g q = s ⊗ₜ[R] (1 : R')) ?_ ⟨0, by simp⟩
      ?_ ?_ (hx ▸ Submodule.mem_top : s ∈ Submodule.span R (Set.range x))
    · rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, by simp [g]⟩
    · rintro a b _ _ ⟨q, hq⟩ ⟨p, hp⟩
      exact ⟨q + p, by simp [hq, hp, TensorProduct.add_tmul]⟩
    · rintro a b _ ⟨q, hq⟩
      refine ⟨MvPolynomial.C (algebraMap R R' a) * q, ?_⟩
      rw [map_mul, MvPolynomial.aeval_C, hq, hC, ← mul_one (algebraMap R R' a),
        ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    obtain ⟨z, rfl⟩ := hz
    obtain ⟨w, rfl⟩ := hw
    exact ⟨z + w, map_add g z w⟩
  | tmul s r =>
    obtain ⟨q, hq⟩ := hs s
    exact ⟨MvPolynomial.C r * q, by rw [map_mul, MvPolynomial.aeval_C, hq, hC]⟩

/-- The statement below for the zero ring. -/
private theorem exists_surjective_of_subsingleton {R : Type u} [CommRing R] [Subsingleton R]
    {S : Type v} [CommRing S] [Algebra R S] :
    letI : Algebra R (S ⊗[R] R) := Algebra.TensorProduct.rightAlgebra
    ∃ (n : ℕ) (d : Fin n → ℕ) (α : ∀ i, Fin (d i) → R)
      (f : (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range fun i : Fin n ↦
        ∏ j : Fin (d i), (MvPolynomial.X i - MvPolynomial.C (α i j)))) →ₐ[R] S ⊗[R] R),
      Function.Surjective f := by
  let : Algebra R (S ⊗[R] R) := Algebra.TensorProduct.rightAlgebra
  have : Subsingleton (S ⊗[R] R) := Algebra.subsingleton R (S ⊗[R] R)
  exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval Fin.elim0) (by simp),
    fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Every finite algebra `S` over `R` becomes, after an injective finite free extension `R'` of `R`,
a quotient of `R'[T_1, …, T_n]` modulo polynomials `∏_j (T_i - α_{ij})`. -/
@[stacks 0531]
theorem exists_finite_free_extension_quotient_split_polynomials
    {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    [Algebra R S] [Module.Finite R S] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R')
      (_ : Module.Finite R R') (_ : Module.Free R R'),
      Function.Injective (algebraMap R R') ∧
        letI : Algebra R' (S ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
        ∃ (n : ℕ) (d : Fin n → ℕ) (α : ∀ i, Fin (d i) → R')
          (f : (MvPolynomial (Fin n) R' ⧸
            Ideal.span (Set.range fun i : Fin n ↦
              ∏ j : Fin (d i), (MvPolynomial.X i - MvPolynomial.C (α i j))))
              →ₐ[R'] S ⊗[R] R'),
          Function.Surjective f := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton S := Algebra.subsingleton R S
    refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ _ _ ↦ Subsingleton.elim _ _, ?_⟩
    exact exists_surjective_of_subsingleton
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := S)
  choose P hP hPx using fun i ↦ Algebra.IsIntegral.isIntegral (R := R) (x i)
  obtain ⟨R', _, _, _, _, _, hPi⟩ := exists_splits_map_fin P hP
  refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance,
    FaithfulSMul.algebraMap_injective R R', ?_⟩
  let : Algebra R' (S ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
  choose roots hroots using fun i ↦ Polynomial.splits_iff_exists_multiset.mp (hPi i)
  let g : MvPolynomial (Fin n) R' →ₐ[R'] S ⊗[R] R' :=
    MvPolynomial.aeval fun i ↦ x i ⊗ₜ[R] (1 : R')
  have hrel (i : Fin n) : g (∏ j : Fin (roots i).toList.length,
      (MvPolynomial.X i - MvPolynomial.C (roots i).toList[j])) = 0 := by
    refine aeval_prod_X_sub_C_eq_zero (P := (P i).map (algebraMap R R')) ?_ _ i ?_
    · simpa only [Polynomial.Monic.leadingCoeff ((hP i).map (algebraMap R R')),
        Polynomial.C_1, one_mul] using hroots i
    · have hi := congrArg (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] R') (hPx i)
      simpa [Polynomial.aeval_def, Polynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq R R' (S ⊗[R] R')] using hi
  refine ⟨n, fun i ↦ (roots i).toList.length, fun i j ↦ (roots i).toList[j],
    Ideal.Quotient.liftₐ _ g fun q hq ↦ RingHom.mem_ker.1 (Ideal.span_le.mpr ?_ hq), fun z ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hrel i
  · obtain ⟨q, rfl⟩ := surjective_aeval_tmul_one hx z
    exact ⟨Ideal.Quotient.mk _ q, rfl⟩
