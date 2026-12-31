/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/SquareStandardEtalePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Preliminaries.CommutativeAlgebra.Etale.DirectedColimitPresentation

/-!
# Square presentations of étale algebras

## Main results

* `Algebra.exists_square_presentation_isUnit_detJacobian_of_etale`: an étale `R`-algebra is
  presented by `n` polynomials in `n` variables whose Jacobian determinant is invertible in the
  quotient.

## References

* [Stacks Project, Tag 00U9](https://stacks.math.columbia.edu/tag/00U9)
* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
-/

@[expose] public section

universe u v

open MvPolynomial

namespace Algebra

private theorem exists_square_presentation_of_bijective_map (R : Type u)
    [CommRing R] (A : Type v) [CommRing A] [Algebra R A] (ι : Type) (σ : Type)
    [Finite σ] (P : SubmersivePresentation R A ι σ) (hbij : Function.Bijective P.map) (n : ℕ)
    (fe : Fin n ≃ σ) :
    ∃ (n : ℕ) (g : Fin n → MvPolynomial (Fin n) R),
      IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range g)) (detJacobian g)) ∧
      Nonempty (A ≃ₐ[R] MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range g)) := by
  classical
  set me : σ ≃ ι := Equiv.ofBijective P.map hbij with hme
  set Q : SubmersivePresentation R A (Fin n) (Fin n) := P.reindex (fe.trans me) fe with hQ
  have hmap : ∀ k : Fin n, Q.map k = k := by
    intro k
    change (fe.trans me).symm (P.map (fe k)) = k
    have hval : P.map (fe k) = me (fe k) := rfl
    rw [hval, Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  set g : Fin n → MvPolynomial (Fin n) R := Q.relation with hg
  have hspan : Ideal.span (Set.range g) = Q.ker := Q.span_range_relation_eq_ker
  -- With `map` the identity the presentation's Jacobian matrix is the full square matrix of
  -- partial derivatives, so its determinant is `detJacobian g`.
  have hjac : Q.jacobiMatrix = Matrix.of fun a b ↦ pderiv a (g b) := by
    ext a b
    simp [PreSubmersivePresentation.jacobiMatrix_apply, hmap, hg]
  have hdet : Q.jacobiMatrix.det = detJacobian g := by rw [hjac]; rfl
  have hunit : IsUnit (algebraMap Q.Ring A (detJacobian g)) := by
    have h := Q.jacobian_isUnit
    rwa [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, hdet] at h
  -- The presentation identifies the quotient by `(g)` with `A`.
  set E : (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range g)) ≃ₐ[R] A :=
    (Ideal.quotientEquivAlgOfEq R hspan).trans (Q.quotientEquiv.restrictScalars R) with hEdef
  have hE : ∀ p : MvPolynomial (Fin n) R,
      E (Ideal.Quotient.mk (Ideal.span (Set.range g)) p) = algebraMap Q.Ring A p := by
    intro p
    simp [hEdef, Ideal.quotientEquivAlgOfEq_mk]
  refine ⟨n, g, ?_, ⟨E.symm⟩⟩
  have h := hunit.map E.symm
  rwa [← hE, E.symm_apply_apply] at h

/-- An étale `R`-algebra is isomorphic to `R[x₁, …, xₙ] ⧸ (g₁, …, gₙ)` for polynomials whose
Jacobian determinant is invertible in the quotient. -/
theorem exists_square_presentation_isUnit_detJacobian_of_etale (R : Type u) [CommRing R]
    (A : Type v) [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    ∃ (n : ℕ) (g : Fin n → MvPolynomial (Fin n) R),
      IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range g)) (detJacobian g)) ∧
        Nonempty (A ≃ₐ[R] MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range g)) := by
  classical
  obtain ⟨ι, σ, _, _, P, hP⟩ :=
    (Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance :
      IsStandardSmoothOfRelativeDimension 0 R A).out
  have : Fintype σ := Fintype.ofFinite σ
  have : Fintype ι := Fintype.ofFinite ι
  -- The variables and the relations are equinumerous, so `map` is a bijection.
  have hle : Nat.card σ ≤ Nat.card ι :=
    P.toPreSubmersivePresentation.card_relations_le_card_vars_of_isFinite
  have hcard : Nat.card σ = Nat.card ι := le_antisymm hle (Nat.le_of_sub_eq_zero hP)
  have hbij : Function.Bijective P.map :=
    (Nat.bijective_iff_injective_and_card P.map).mpr ⟨P.map_inj, hcard⟩
  -- Reindex so that `map` becomes the identity of `Fin n`.
  set n : ℕ := Fintype.card σ with hn
  set fe : Fin n ≃ σ := (Fintype.equivFin σ).symm with hfe
  exact exists_square_presentation_of_bijective_map R A ι σ P hbij n fe

end Algebra
