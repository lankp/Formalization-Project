/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.FiniteGeneration
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# The example of a complete intersection of codimension two

For a field `k`, let `A = k[s, t]`, realized as `k[X][X]` with `s = C X` and `t = X`, and let
`A' = A / (s²)` and `R = A / (s², t²)`.  This file applies the restriction of cohomology operators
([Lan26l, Lemma 4.6]) to `A → A' → R` and the linear forms dual to the class of `s²`, and the finite
generation of Ext ([Lan26l, Theorem 4.7]) to the regular sequence `s², t²`.  Neither `A → A'` nor
`A' → R` is an isomorphism, and the linear forms are not zero.

## Main results

* `FourierMukai.CompleteIntersection.exists_map_diagonalExtOperator_eq_twoVariables`: the operators
  over `R` and over `A'` agree after restriction of scalars to `A'`.
* `FourierMukai.CompleteIntersection.exists_finset_span_ext_eq_top_twoVariables`: for bounded
  complexes `M`, `N` with finite cohomology, $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ is generated
  by finitely many homogeneous elements over a polynomial ring in two variables over `R`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.6 and
  Theorem 4.7.
-/

@[expose] public section

open CategoryTheory Polynomial RingTheory.Sequence

open Algebra.Extension (conormalBasis conormalBasis_coord_conormalClass conormalClass)

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k : Type u) [Field k]

/-- The sequence `s², t²` in `k[s, t]`. -/
def squares : Fin 2 → k[X][X] :=
  ![C (X ^ 2), X ^ 2]

/-- The ring `A' = k[s, t] / (s²)`.  An abbreviation, so that the ring structure of a quotient ring
and its algebra structures apply. -/
abbrev SquareQuotient : Type u :=
  k[X][X] ⧸ Ideal.span (Set.range fun i : Fin 1 ↦ squares k i.castSucc)

/-- The ring `R = k[s, t] / (s², t²)`.  An abbreviation, so that the ring structure of a quotient
ring and its algebra structures apply. -/
abbrev SquaresQuotient : Type u :=
  k[X][X] ⧸ Ideal.span (Set.range (squares k))

/-- The surjection `A' → R`. -/
def squareQuotientMap : SquareQuotient k →ₐ[k] SquaresQuotient k :=
  Ideal.Quotient.factorₐ k (Ideal.span_mono (Set.range_comp_subset_range _ _))

/-- The ring `R` as an algebra over `A'`. -/
local instance : Algebra (SquareQuotient k) (SquaresQuotient k) :=
  (squareQuotientMap k).toRingHom.toAlgebra

local instance : IsScalarTower k (SquareQuotient k) (SquaresQuotient k) :=
  .of_algebraMap_eq fun x ↦ ((squareQuotientMap k).commutes x).symm

/-- The surjection `A → A'`, as an extension of `A'`. -/
def squareExtension : Algebra.Extension.{u} k (SquareQuotient k) :=
  .ofSurjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective

/-- The surjection `A → R`, as an extension of `R`. -/
def squaresExtension : Algebra.Extension.{u} k (SquaresQuotient k) :=
  .ofSurjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective

lemma ker_squareExtension : (squareExtension k).ker =
    Ideal.span (Set.range fun i : Fin 1 ↦ squares k i.castSucc) :=
  Ideal.mk_ker (I := Ideal.span (Set.range fun i : Fin 1 ↦ squares k i.castSucc))

lemma ker_squaresExtension : (squaresExtension k).ker = Ideal.span (Set.range (squares k)) :=
  Ideal.mk_ker (I := Ideal.span (Set.range (squares k)))

/-- The sequence `s², t²` is weakly regular: `s²` is a nonzerodivisor in `k[s, t]`, and if `s²`
divides `t² b`, it divides the coefficients of `b`. -/
lemma isWeaklyRegular_squares : IsWeaklyRegular k[X][X] (List.ofFn (squares k)) := by
  have hl : List.ofFn (squares k) = [C (X ^ 2)] ++ [X ^ 2] := by
    simp [squares, List.ofFn_succ]
  rw [hl, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  refine ⟨IsSMulRegular.of_ne_zero (by simp), fun b hb ↦ ?_⟩
  rw [Ideal.ofList_singleton, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton,
    C_dvd_iff_dvd_coeff] at hb ⊢
  intro n
  simpa [coeff_X_pow_mul] using hb (n + 2)

/-- For `A = k[s, t]`, `A' = A / (s²)` and `R = A / (s², t²)` there are linear forms `ν'` and `ν` on
the conormal modules of `A → A'` and `A → R`, with value `1` at the class of `s²` and value `0` for
`ν` at the class of `t²`, such that for every `M` in `D(R)` the operator of `ν` on `M` restricts to
the operator of `ν'` over `A'`, as in [Lan26l, Lemma 4.6]. -/
theorem exists_map_diagonalExtOperator_eq_twoVariables :
    ∃ (ν' : (squareExtension k).Cotangent →ₗ[SquareQuotient k] SquareQuotient k)
      (ν : (squaresExtension k).Cotangent →ₗ[SquaresQuotient k] SquaresQuotient k),
      ν' (conormalClass (ker_squareExtension k) 0) = 1 ∧
      ν (conormalClass (ker_squaresExtension k) 0) = 1 ∧
      ν (conormalClass (ker_squaresExtension k) 1) = 0 ∧
      ∀ M : DerivedCategory (ModuleCat.{u} (SquaresQuotient k)),
        (ModuleCat.restrictScalars.{u, u, u}
              (algebraMap (SquareQuotient k) (SquaresQuotient k))).mapDerivedCategory.map
            (diagonalExtOperator (conormalExtClass (squaresExtension k) ν) M) ≫
          ((ModuleCat.restrictScalars.{u, u, u} (algebraMap (SquareQuotient k)
            (SquaresQuotient k))).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app M =
        diagonalExtOperator (conormalExtClass (squareExtension k) ν')
          ((ModuleCat.restrictScalars.{u, u, u} (algebraMap (SquareQuotient k)
            (SquaresQuotient k))).mapDerivedCategory.obj M) := by
  have h := isWeaklyRegular_squares k
  have h₀ := h.ofFn_castSucc
  have h₁ := conormalBasis_coord_conormalClass (ker_squareExtension k) h₀
  have h₂ := conormalBasis_coord_conormalClass (ker_squaresExtension k) h
  refine ⟨(conormalBasis (ker_squareExtension k) h₀).coord 0,
    (conormalBasis (ker_squaresExtension k) h).coord 0, (h₁ 0 0).trans (ite_eq_left rfl),
    (h₂ 0 0).trans (ite_eq_left rfl), (h₂ 0 1).trans (ite_eq_right (by decide)), fun M ↦ ?_⟩
  exact map_diagonalExtOperator_conormalExtClass _ _ _
    (dual_cotangentMap_ofSurjectiveHom Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
      (fun _ ↦ rfl) (ker_squareExtension k) (ker_squaresExtension k) h₁ h₂ 0) M

/-- For `R = k[s, t] / (s², t²)` there are two classes in $\operatorname{Ext}^2_{R \otimes_k R}(R,
R)$ through which $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ is generated by finitely many
homogeneous elements over a polynomial ring in two variables over `R`, for all complexes `M` and `N`
with bounded and finite cohomology, as in [Lan26l, Theorem 4.7] with `c = 2`. -/
theorem exists_finset_span_ext_eq_top_twoVariables :
    ∃ χ : Fin 2 → Abelian.Ext (diagonalModule k (SquaresQuotient k))
        (diagonalModule k (SquaresQuotient k)) 2,
      ∀ M N : DerivedCategory (ModuleCat.{u} (SquaresQuotient k)),
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} (SquaresQuotient k) ↦ Module.Finite (SquaresQuotient k) X) M →
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} (SquaresQuotient k) ↦ Module.Finite (SquaresQuotient k) X) N →
        letI := extModuleOfClasses χ M N
        ∃ E : Finset (Σ n : ℤ, (M ⟶ N⟦n⟧)),
          Submodule.span (MvPolynomial (Fin 2) (SquaresQuotient k))
            ((fun e ↦ DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) e.1 e.2) ''
              (E : Set (Σ n : ℤ, (M ⟶ N⟦n⟧)))) = ⊤ := by
  have h := isWeaklyRegular_squares k
  exact ⟨fun i ↦ conormalExtClass _ ((conormalBasis (ker_squaresExtension k) h).coord i),
    fun M N hM hN ↦ finite_ext_of_isWeaklyRegular
      (ringKrullDim_ne_top_of_finiteType (κ := k)) (squares k) h (Ideal.Quotient.mkₐ k _)
      Ideal.Quotient.mk_surjective (ker_squaresExtension k) _
        (conormalBasis_coord_conormalClass (ker_squaresExtension k) h) hM hN⟩

end FourierMukai.CompleteIntersection
