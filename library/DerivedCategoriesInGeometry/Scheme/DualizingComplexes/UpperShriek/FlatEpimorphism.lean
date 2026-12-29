/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/FlatEpimorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelCriterion
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.Invertibility
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.DualizingDerivedHom
public import Preliminaries.MoreOnAlgebra.Devissage.DerivedHomCoproductsLargeUniverse
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityInvertibleKernel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.DerivedTensorUnconditional
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityBundleConjugation
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomPerfectTensor
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Mathlib.Algebra.Homology.Double
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.TensorComplex.TensorUnitIso
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.ProjectiveComparison
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.RepresentativeDiagonal
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedTheta
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedBelowCase
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.PerfectAndCurrying
public import Preliminaries.MoreOnAlgebra.Perfect.SystemDuality
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatBaseChange

/-!
# Upper shriek along a map whose spectrum map is an open immersion

[Stacks, Tag 0C0H] computes the algebraic upper shriek functor of a ring map `φ : R → R'` whose
spectrum map `Spec(R') → Spec(R)` is an open immersion: `φ^!` is `- ⊗_R^L R'`.  This file proves
that general clause, at every polynomial presentation of `φ` and every module universe; the
clause of a localization at one element is in
`StacksFrontier.RingTheory.Dualizing.UpperShriek.LocalizationAway`.

What the argument uses of an open immersion is that `φ` is flat, of finite presentation and an
epimorphism of rings, that is `R' ⊗_R R' = R'`; the statements below are made in that generality,
and `Dualizing.flat_finitePresentation_isEpi_of_isOpenImmersion` reads the three properties off
the open immersion.

## Implementation notes

The source deduces the general clause from `R' ⊗_R R' = R'` and flat base change for `φ^!`,
[Stacks, Tag 0BZN] or [Stacks, Tag 0BZR], applied to the base change of `φ` along itself, which is
an isomorphism.  Here the base change is made on cohomology instead, where it is
[Stacks, Tag 0A6A] for the flat map `P → P'`, and no compatibility of projection formulas is
involved.  Writing `ψ : P → R'` for the presentation and `ψ' : P' → R'` for the evaluation, the
cohomology of `RHom_P(R', P)` is `Ext_P(R', P)` ([Stacks, Tag 0A71]), whose base change to `P'` is
`Ext_{P'}(R' ⊗_P P', P')` because `R'` is perfect over `P`; `R' ⊗_P P'` is `R'` with `P'` acting
through `ψ'`, and an `R'`-module is its own base change to `P'`, both by
`Dualizing.FlatEpimorphism.baseChangeIso`.  This compares the two cohomologies as `P'`-modules,
hence as `R'`-modules since `ψ'` is surjective.  The second complex is known: `ψ'` presents the
identity of `R'`, whose upper shriek is computed by the clause of a localization at `1 ∈ R'`
together with [Stacks, Tag 0BZJ], so `RHom_{P'}(R', P')` is `R'` in degree `n`.  Hence so is
`RHom_P(R', P)`, an object of `D(R')` with the cohomology of a single module in a single degree
being that single complex, and `φ^!(R) = RHom_P(R', P)[n] = R'`.  [Stacks, Tag 0BZU] turns this
into the statement about the functor, `φ` being flat of finite presentation, hence perfect.

The source assumes `R` Noetherian.  Nothing here needs it: an open immersion is of finite
presentation by itself, and the perfectness of `R'` over the polynomial algebra comes from
[Stacks, Tag 067J] and [Stacks, Tag 068Y] in their finite presentation forms.

## References

* [Stacks Project, Tag 0C0H](https://stacks.math.columbia.edu/tag/0C0H)
* [Stacks Project, Tag 0A6A](https://stacks.math.columbia.edu/tag/0A6A)
* [Stacks Project, Tag 0A71](https://stacks.math.columbia.edu/tag/0A71)
* [Stacks Project, Tag 0BZJ](https://stacks.math.columbia.edu/tag/0BZJ)
* [Stacks Project, Tag 0BZU](https://stacks.math.columbia.edu/tag/0BZU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings TensorProduct

attribute [local instance 10000] HasDerivedCategory.standard

universe u v

namespace Dualizing.FlatEpimorphism

section Epi

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {n : ℕ}
  (ψ : MvPolynomial (Fin n) R →+* R') (hψ : ψ.comp MvPolynomial.C = algebraMap R R')

/-- The base change `MvPolynomial (Fin n) R → MvPolynomial (Fin n) R'` of `R → R'`. -/
abbrev polyMap : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R' :=
  MvPolynomial.map (algebraMap R R')

/-- `R'[x_1, …, x_n]` as a module over `R[x_1, …, x_n]`, the left factor of the base change. -/
abbrev leftFactor (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R'] (n : ℕ) :
    ModuleCat (MvPolynomial (Fin n) R) :=
  (ModuleCat.restrictScalars (polyMap (R := R) (R' := R') (n := n))).obj
    (ModuleCat.of (MvPolynomial (Fin n) R') (MvPolynomial (Fin n) R'))

section

variable (N : ModuleCat.{max v u} R')

local notation "Q" => leftFactor R R' n

end

end Epi

end Dualizing.FlatEpimorphism
