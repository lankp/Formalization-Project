/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/AlternatingComparisonReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AlternatingDerivedGlobalSections


/-!
# The alternating Čech comparison and quasi-isomorphisms

Let `(X, O_X)` be a ringed space, `U` a finite open cover of `X` and `K` a complex of `O_X`-modules.
The comparison `Tot(Č_alt(U, K)) ⟶ RΓ(X, K)` is an isomorphism if and only if the map from `K` to
its K-injective resolution induces a quasi-isomorphism of total alternating Čech complexes.

## Main definitions

* `DCAG.Cech.alternatingCechResolutionTotalMap`: the induced map of total alternating Čech
  complexes.

## Main results

* `DCAG.Cech.isIso_alternatingCechToDerivedComparison_app_iff`: the equivalence.

## References

* [Stacks Project, Tag 08C1](https://stacks.math.columbia.edu/tag/08C1)
* [Stacks Project, Tag 08C2](https://stacks.math.columbia.edu/tag/08C2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

universe u

namespace DCAG.Cech

noncomputable section

variable (X : TopCat.{u})

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]

attribute [local instance] HasDerivedCategory.standard

variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The map of total alternating Čech complexes induced by the map from a complex to its K-injective
resolution. -/
noncomputable def alternatingCechResolutionTotalMap {I : Type u} (U : I → Opens X)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    (alternatingCechTotalComplexFunctor U).obj ((underlyingPresheafComplexFunctor X R).obj K) ⟶
      (alternatingCechTotalComplexFunctor U).obj
        ((underlyingPresheafComplexFunctor X R).obj ((kInjectiveResolution X R).obj K)) :=
  (alternatingCechTotalComplexFunctor U).map
    ((underlyingPresheafComplexFunctor X R).map (kInjectiveResolutionUnit X R K))

/-- The image of `alternatingCechResolutionTotalMap` in the derived category is
`alternatingCechResolutionMap`. -/
theorem alternatingCechResolutionMap_eq {I : Type u} (U : I → Opens X)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    alternatingCechResolutionMap X R U K =
      DerivedCategory.Q.map (alternatingCechResolutionTotalMap X R U K) :=
  rfl

/-- The comparison `alternatingCechToDerivedComparison` is an isomorphism at `K` if and only if
`alternatingCechResolutionTotalMap` is a quasi-isomorphism. -/
theorem isIso_alternatingCechToDerivedComparison_app_iff
    {I : Type u} [Finite I] (U : I → Opens X) (hU : (⊤ : Opens X) = iSup U)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    IsIso ((alternatingCechToDerivedComparison X R U hU).app K) ↔
      QuasiIso (alternatingCechResolutionTotalMap X R U K) := by
  rw [alternatingCechToDerivedComparison_app, alternatingCechResolutionMap_eq,
    ← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact isIso_comp_right_iff _ _

/-- The comparison `alternatingCechToDerivedComparison` is an isomorphism at `K` if
`alternatingCechResolutionTotalMap` is a quasi-isomorphism. -/
theorem isIso_alternatingCechToDerivedComparison_app
    {I : Type u} [Finite I] (U : I → Opens X) (hU : (⊤ : Opens X) = iSup U)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    (h : QuasiIso (alternatingCechResolutionTotalMap X R U K)) :
    IsIso ((alternatingCechToDerivedComparison X R U hU).app K) :=
  (isIso_alternatingCechToDerivedComparison_app_iff X R U hU K).mpr h

end

end DCAG.Cech

end
