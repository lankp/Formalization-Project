/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/ThickeningQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift

/-!
# The derived direct image along a homeomorphism onto a closed subset

Let `g` be a morphism of ringed spaces whose underlying continuous map is a homeomorphism onto a
closed subset.

## Main definitions

* `DCAG.Thickenings.derivedPushforwardQIsoOfIsClosedEmbedding`: `Rg_*` is computed by applying `g_*`
  termwise.
* `DCAG.Thickenings.derivedPushforwardSingleIso`: `Rg_*` of a module placed in degree zero is its
  direct image placed in degree zero.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open StrictlyPerfect
open CochainComplex.DerivedExtensionScalars
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Thickenings

/-! ### The derived pushforward along a closed embedding, computed termwise -/

section ClosedEmbedding

open RingedSpaceModuleAdjunction

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (g : X ⟶ Y)

/-- **`Rg_*` is computed by applying `g_*` termwise**, for a morphism of ringed spaces whose
underlying continuous map is a homeomorphism onto a closed subset: for every complex `C` of
`𝒪_X`-modules, `Rg_*(QC) ≅ Q(g_*C)`.

Pushforward along such a `g` is exact ([Stacks, Tag 08KS],
`DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward`), so the functor it induces on
derived categories is already a total right derived functor; the isomorphism of the two models is
`DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived`, and
`CategoryTheory.Functor.mapDerivedCategoryFactors` evaluates the induced functor on the class of
a complex. -/
public def derivedPushforwardQIsoOfIsClosedEmbedding
    (hg : Topology.IsClosedEmbedding (ConcreteCategory.hom g.hom.base))
    (C : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    (derivedPushforward g).obj (DerivedCategory.Q.obj C) ≅
      DerivedCategory.Q.obj (((modulePushforward g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj C) :=
  letI := DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward g hg
  ((DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived
      (modulePushforward g)).app (DerivedCategory.Q.obj C)).symm ≪≫
    (modulePushforward g).mapDerivedCategoryFactors.app C

end ClosedEmbedding

/-! ### Two auxiliary identifications -/

section ClosedEmbeddingSingle

open RingedSpaceModuleAdjunction

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (g : X ⟶ Y)

/-- **`Rg_*` of a module placed in degree zero is its pushforward placed in degree zero**, for a
morphism of ringed spaces whose underlying continuous map is a homeomorphism onto a closed
subset. -/
public def derivedPushforwardSingleIso
    (hg : Topology.IsClosedEmbedding (ConcreteCategory.hom g.hom.base))
    (M : SheafOfModules.{u} (structureSheafRing X)) :
    (derivedPushforward g).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj M) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) 0).obj
        ((modulePushforward g).obj M) :=
  (derivedPushforward g).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ
        (SheafOfModules.{u} (structureSheafRing X)) 0).app M) ≪≫
    derivedPushforwardQIsoOfIsClosedEmbedding g hg _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePushforward g) (ComplexShape.up ℤ) 0).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (SheafOfModules.{u} (structureSheafRing Y)) 0).app
      ((modulePushforward g).obj M)).symm

end ClosedEmbeddingSingle

end DCAG.Thickenings

end
