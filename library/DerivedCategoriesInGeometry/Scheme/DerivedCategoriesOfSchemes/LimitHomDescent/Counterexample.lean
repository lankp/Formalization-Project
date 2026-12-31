/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/LimitHomDescent/Counterexample.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LimitHomDescent.ExtensionByZero
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionComplexLevel
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.DerivedCategories.Perfect.LimitHomDescent.System
public import SchemeTheory.Schemes.QuasiCoherent.AffineTildeComposition

/-!
# The structure sheaf in degree zero is perfect

For a scheme `X` the object `𝒪_X[0]` of `D(𝒪_X)` is perfect.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.DescentSituation

/-- The structure sheaf placed in degree zero, as an object of `D(𝒪_X)`. -/
abbrev unitObj (X : Scheme.{u}) : DCAG.LimitHomDescent.DMod X :=
  (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)

/-- The structure sheaf in degree zero is perfect. -/
theorem isPerfect_unitObj (X : Scheme.{u}) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) (unitObj X) :=
  ⟨(CochainComplex.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf),
    isPerfectComplex_single_of_isFiniteLocallyFree X _ (isFiniteLocallyFree_unit X),
    ⟨((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app _).symm⟩⟩

end AlgebraicGeometry.DescentSituation
