/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/SingleKernel.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularBoundedCoherentPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.KernelVariableBox
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.FlatDegreewise
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkDerivedTensorTransport
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.BoundedBelowDescent
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationRestrictScalars
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZero
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.TorAmplitude.BoundedBelowTensor
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorDegreeZero
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleAcyclic
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Equivalence
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.StalkMap
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.Schemes.TopoiBridge.Basic

/-!
# The derived pullback of a module along a flat projection

## Main definitions

* `AlgebraicGeometry.fourierMukaiPullbackSingleIso`: if `pr₁ : X ×_S Y ⟶ X` is flat, then
  `L pr_1^*(ℱ[0]) ≅ (pr_1^*ℱ)[0]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The first projection `pr₁ : X ×_S Y ⟶ X` as a morphism of ringed spaces. An abbreviation, so
that the lemmas on ringed spaces apply. -/
abbrev fourierMukaiFst : (Limits.pullback f g).toRingedSpace ⟶ X.toRingedSpace :=
  (Limits.pullback.fst f g).toLRSHom.toShHom

/-- If `pr₁ : X ×_S Y ⟶ X` is flat, then `L pr_1^*(ℱ[0]) ≅ (pr_1^*ℱ)[0]`, naturally in the module
`ℱ`. -/
def fourierMukaiPullbackSingleIso (hflat : AlgebraicGeometry.IsFlat (fourierMukaiFst f g)) :
    DerivedCategory.singleFunctor X.Modules 0 ⋙ fourierMukaiPullback f g ≅
      modulePullback (fourierMukaiFst f g) ⋙
        DerivedCategory.singleFunctor (Limits.pullback f g).Modules 0 :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQh _ 0) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.singleFunctor _ 0)
      (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackComparisonIsoOfIsFlat _ hflat) ≪≫
    DCAG.DerivedFunctor.mapSingleQhIso (modulePullback (fourierMukaiFst f g)) 0

end AlgebraicGeometry
