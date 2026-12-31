/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativePseudoCoherentPolynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Composition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward

/-!
# Adjoining variables to a relatively pseudo-coherent algebra

Let `R → A` be a finite-type ring map and suppose `A` is pseudo-coherent relative to `R`
(Stacks 065I). Adjoining finitely many variables preserves that: `A[y₁, …, yₙ]` is again
pseudo-coherent relative to `R`.

## Main results

* `PseudoCoherence.isModuleRelativelyPseudoCoherent_mvPolynomial_of_relative` is the statement
  in every degree.

## References

* [Stacks Project, Tag 067D](https://stacks.math.columbia.edu/tag/067D)
* [Stacks Project, Tag 065I](https://stacks.math.columbia.edu/tag/065I)
-/

@[expose] public section

open CategoryTheory

universe u

namespace PseudoCoherence

attribute [local instance] HasDerivedCategory.standard

/-- Adjoining finitely many variables preserves relative pseudo-coherence. If `A` is a
finite-type `R`-algebra that is pseudo-coherent relative to `R`, then so is `A[y₁, …, yₙ]`. -/
theorem isModuleRelativelyPseudoCoherent_mvPolynomial_of_relative
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (n : ℕ)
    (hA : IsModuleRelativelyPseudoCoherent (R := R) (A := A) A) :
    IsModuleRelativelyPseudoCoherent (R := R) (A := MvPolynomial (Fin n) A)
      (MvPolynomial (Fin n) A) :=
  (relativelyPseudoCoherent_iff_of_comp (R := R) (A := A) (B := MvPolynomial (Fin n) A) hA
    _ 0).2.mp (isModuleRelativelyPseudoCoherent_mvPolynomial_self A n)

end PseudoCoherence
