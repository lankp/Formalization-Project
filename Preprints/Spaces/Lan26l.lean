/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.DiagonalAction.Defs
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory

/-!
# The numbered results of [Lan26l] proved in the second tier

Lemma 4.2 and Theorem 4.7 of [Lan26l], stated against the vocabulary of
`FourierMukai/CompleteIntersection/DiagonalAction/Defs.lean` and proved by `sorry`: the challenge of
Lake's comparator `comparator/Spaces/Lan26l.json`, whose solution is
`FourierMukaiTest/Comparator/Spaces/Lan26l.lean`.  A theorem is named after the label of its result.
The results not stated are listed, with the reason, in `Preprints/Lan26l.todo`.

## Implementation notes

$\operatorname{Ext}^n_R(M, N)$ is written as the morphisms `M ⟶ N⟦n⟧` of the derived category, and
$\xi \otimes^{\mathbf L}_R M$ is `FourierMukai.CompleteIntersection.diagonalExtOperator ξ M`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*.
-/

namespace Lan26l

section

open CategoryTheory FourierMukai.CompleteIntersection
open ModuleCat.Algebra
open scoped TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Lemma 4.2** (`lem:central`), first claim: the operators
$\xi \otimes^{\mathbf L}_R -$ are central.

Source statement: "Let $\xi\in\operatorname{Ext}^2_{R\otimes_k R}(R,R)$. Choose $M,N\in D(R)$. For
every $u\colon M\to N[n]$,
$$(\xi\otimes_R^{\mathbf{L}}N)[n]\circ u=u[2]\circ(\xi\otimes_R^{\mathbf{L}}M).$$"

The two sides end in $N[2][n]$ and $N[n][2]$, which are compared by the canonical isomorphism
`shiftFunctorComm`. -/
theorem lem_central_commutation {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    {M N : DerivedCategory (ModuleCat.{u} R)} (n : ℤ) (u : M ⟶ N⟦n⟧) :
    u ≫ (diagonalExtOperator ξ N)⟦n⟧' ≫ (shiftFunctorComm _ 2 n).hom.app N =
      diagonalExtOperator ξ M ≫ u⟦(2 : ℤ)⟧' := by
  sorry

/-- **Lemma 4.2** (`lem:central`), second claim: the graded module over the symmetric algebra.

Source statement: "Consequently, $\oplus_{n\in\mathbb{Z}}\operatorname{Ext}^n_R(M,N)$ is a graded
module over the symmetric algebra $\operatorname{Sym}_R(\operatorname{Ext}^2_{R\otimes_k R}(R,R))$
where the Ext module inside the symmetric algebra is placed in degree two."

This reads as the printed statement as follows.  The proof in the source defines the action by
$\xi \cdot u = u[2] \circ (\xi \otimes^{\mathbf L}_R M)$ on the generators $\xi$ and extends it
uniquely to the symmetric algebra.  Here there is exactly one module structure that is compatible
with the module structure over $R$, for which the generators act by this formula, and which is
graded: an element of degree $e$ sends $\operatorname{Ext}^n$ to $\operatorname{Ext}^{e+n}$. -/
theorem lem_central_graded_module {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (M N : DerivedCategory (ModuleCat.{u} R)) :
    ∃! _ : Module (SymmetricAlgebra R (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2))
        (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)),
      IsScalarTower R (SymmetricAlgebra R (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2))
        (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) ∧
      (∀ (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) (n : ℤ) (u : M ⟶ N⟦n⟧),
        SymmetricAlgebra.ι R _ ξ • DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) n u =
          DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) (n + 2) (diagonalExtOperator ξ M ≫ u⟦(2 : ℤ)⟧' ≫
            (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app N)) ∧
      SetLike.GradedSMul (SymmetricAlgebra.homogeneousSubmodule R
          (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) 2)
        fun n ↦ LinearMap.range (DirectSum.lof R ℤ (fun n ↦ (M ⟶ N⟦n⟧)) n) := by
  sorry

/-- **Theorem 4.7** (`thm:finite_generation`): finite generation over the ring of operators.

Source statement: "Let $B$ be a regular finite type $k$-algebra. Suppose $f_1,\ldots,f_c$ is a
regular sequence in $B$. Set $R:=B/(f_1,\ldots,f_c)$. There exist
$\chi_1,\ldots,\chi_c\in\operatorname{Ext}^2_{R\otimes_k R}(R,R)$ such that for all
$M,N\in D^b_{\operatorname{coh}}(R)$, the graded module
$\oplus_{n\in\mathbb{Z}}\operatorname{Ext}^n_R(M,N)$ is finitely generated over the polynomial ring
$R[t_1,\ldots,t_c]$ where each formal variable $t_i$ has degree two and acts via
$\chi_i\otimes_R^{\mathbf{L}}-$."

This reads as the printed statement as follows.  The four conditions on the module structure over
$R[t_1, \ldots, t_c]$ say that it is compatible with the one over $R$, that $t_i$ acts by
$u \mapsto u[2] \circ (\chi_i \otimes^{\mathbf L}_R M)$, that it is graded with $t_i$ in degree two,
and that the module is finitely generated.  The first two determine the module structure, as the
$t_i$ generate the polynomial ring over $R$.  The ring $R$ is given by a surjection $B \to R$ with
kernel $(f_1, \ldots, f_c)$, and the sequence may be weakly regular, so that $R = 0$ is allowed. -/
theorem thm_finite_generation {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [IsRegularRing B] {fs : List B}
    (hfs : RingTheory.Sequence.IsWeaklyRegular B fs) {R : Type u} [CommRing R] [Algebra k R]
    (φ : B →ₐ[k] R) (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.ofList fs) :
    ∃ χ : Fin fs.length → Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2,
      ∀ M N : DerivedCategory (ModuleCat.{u} R),
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M →
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N →
        ∃ _ : Module (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)),
          IsScalarTower R (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) ∧
          (∀ (i : Fin fs.length) (n : ℤ) (u : M ⟶ N⟦n⟧),
            (MvPolynomial.X i : MvPolynomial (Fin fs.length) R) •
                DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) n u =
              DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) (n + 2)
                (diagonalExtOperator (χ i) M ≫ u⟦(2 : ℤ)⟧' ≫
                  (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app
                    N)) ∧
          SetLike.GradedSMul (fun e : ℤ ↦ MvPolynomial.weightedHomogeneousSubmodule R
              (fun _ : Fin fs.length ↦ (2 : ℤ)) e)
            (fun n ↦ LinearMap.range (DirectSum.lof R ℤ (fun n ↦ (M ⟶ N⟦n⟧)) n)) ∧
          Module.Finite (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) := by
  sorry

end

end Lan26l
