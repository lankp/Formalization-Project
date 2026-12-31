/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/Polynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Mathlib.Topology.KrullDimension
public import Preliminaries.CommutativeAlgebra.Polynomial.Numerical
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic

/-!
# Polynomial functions by induction on a dimension

Let `S` be a set with a dimension `S → ℕ`, and attach to each element of `S` a function `ℤʳ → ℚ`.
If the functions attached to elements of dimension zero are constant, and every first difference of
the function of an element is the difference of the functions of two elements of smaller dimension,
then each function is a polynomial whose total degree is at most the dimension of the element.

## Main results

* `MvPolynomial.coe_totalDegree_le_of_totalDegree_le`: a natural number bounding the total degree
  gives a bound in `WithBot ℕ∞`.
* `MvPolynomial.exists_totalDegree_le_of_dimension_descent`: the induction on the dimension.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
-/

@[expose] public noncomputable section

namespace MvPolynomial

variable {r : ℕ}

/-- If the total degree of `P` is at most `d` and `d ≤ D` in `WithBot ℕ∞`, then it is at most
`D`. -/
theorem coe_totalDegree_le_of_totalDegree_le {P : MvPolynomial (Fin r) ℚ} {d : ℕ}
    {D : WithBot ℕ∞} (hP : P.totalDegree ≤ d) (hd : (d : WithBot ℕ∞) ≤ D) :
    (P.totalDegree : WithBot ℕ∞) ≤ D :=
  le_trans (by exact_mod_cast hP) hd

/-- Let `S` have a dimension `dim : S → ℕ`, and let `chi F : ℤʳ → ℚ` for `F ∈ S`. Suppose that
`chi F` is a constant polynomial if `dim F = 0`, and that otherwise each first difference of `chi F`
is `chi G₁ - chi G₂` with `dim G₁, dim G₂ < dim F`. Then `chi F` is given by a rational polynomial
of total degree at most `dim F`. -/
theorem exists_totalDegree_le_of_dimension_descent {S : Type*} (dim : S → ℕ)
    (chi : S → (Fin r → ℤ) → ℚ)
    (hbase : ∀ F : S, dim F = 0 →
      ∃ P : MvPolynomial (Fin r) ℚ, P.totalDegree ≤ 0 ∧
        ∀ n : Fin r → ℤ, eval (fun j ↦ (n j : ℚ)) P = chi F n)
    (hstep : ∀ F : S, dim F ≠ 0 → ∀ i : Fin r,
      ∃ G₁ G₂ : S, dim G₁ < dim F ∧ dim G₂ < dim F ∧
        ∀ n : Fin r → ℤ,
          chi F (Function.update n i (n i + 1)) - chi F n = chi G₁ n - chi G₂ n)
    (F : S) :
    ∃ P : MvPolynomial (Fin r) ℚ, P.totalDegree ≤ dim F ∧
      ∀ n : Fin r → ℤ, eval (fun j ↦ (n j : ℚ)) P = chi F n := by
  induction h : dim F using Nat.strong_induction_on generalizing F with
  | _ d ih =>
    subst h
    by_cases h0 : dim F = 0
    · simpa only [h0] using hbase F h0
    · choose G₁ G₂ hG₁ hG₂ hchi using hstep F h0
      choose P₁ hd₁ hP₁ using fun i ↦ ih _ (hG₁ i) (G₁ i) rfl
      choose P₂ hd₂ hP₂ using fun i ↦ ih _ (hG₂ i) (G₂ i) rfl
      have hdeg (i : Fin r) : (P₁ i - P₂ i).totalDegree ≤ dim F - 1 := by
        have := totalDegree_sub (P₁ i) (P₂ i)
        have := hd₁ i
        have := hd₂ i
        have := hG₁ i
        have := hG₂ i
        lia
      obtain ⟨P, hP, hPn⟩ := exists_totalDegree_le_of_forall_fwdDiff (dim F - 1) (chi F)
        (fun i ↦ P₁ i - P₂ i) hdeg fun i n ↦ by rw [map_sub, hP₁, hP₂, hchi]
      exact ⟨P, by lia, hPn⟩

end MvPolynomial

end
