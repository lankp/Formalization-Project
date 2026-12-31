/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FundamentalGroup/DualSectionsInfinitesimal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.ModulesOnSites.Sheaf.FreeTensorFree
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import Preliminaries.ModulesOnSites.Sheaf.RelationsKernel
public import Preliminaries.ModulesOnSites.Sheaf.SliceScalarRestriction
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.SectionsComplete
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualPullback
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.FiniteLocallyFree
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcLocalAtTarget
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.LimitsOfSchemes.CutOut
public import SchemeTheory.LimitsOfSchemes.StageColimit
public import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Filtration
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.UniversalProperty
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.Basic
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Schemes.TopoiBridge.Basic
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.TopologiesOnSchemes.FpqcOverSiteDichotomy
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf

/-!
# The inverse image of the dual of a finite locally free module

For a finite locally free module `N` on a scheme `X` and a morphism `g : Y ⟶ X` one has
`g^*(N^∨) ≅ (g^* N)^∨`.

## Main definitions

* `pullbackDualSheafIso`: this isomorphism.

## Main results

* `pullbackDualSheafIso_unit_apply`: its values on the inverse images of linear forms.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0GMX
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open DCAG.AlgebraicGeometry.ReflexiveModules (dualSheaf dualPairing dualMap
  dualPairing_terminal dualMap_id)

open DCAG.RelativeSpec DCAG.Thickenings
open scoped AlgebraicGeometry

universe u

namespace DCAG.FundamentalGroup

attribute [local instance] CategoryTheory.Abelian.toPreadditive

/-! ### The dual base-change isomorphism at Mathlib's pullback -/

/-- The isomorphism `g^*(N^∨) ≅ (g^* N)^∨` for a finite locally free module `N`. -/
def pullbackDualSheafIso {X Y : Scheme.{u}} (g : Y ⟶ X) (N : X.Modules)
    (hN : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N) :
    (Scheme.Modules.pullback g).obj (dualSheaf N) ≅
      dualSheaf ((Scheme.Modules.pullback g).obj N) :=
  @asIso _ _ _ _ (DCAG.Chow.pullbackDualMap g N) (DCAG.Chow.pullbackDualMap_isIso g N hN)

/-- The isomorphism `g^*(N^∨) ≅ (g^* N)^∨` sends the inverse image of a linear form `s` to the
linear form whose value at the inverse image of `m` is the inverse image of the function `s(m)`. -/
theorem pullbackDualSheafIso_unit_apply {X Y : Scheme.{u}} (g : Y ⟶ X) (N : X.Modules)
    (hN : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N) (U : X.Opens)
    (s : (dualSheaf N).val.obj (op U)) (m : N.val.obj (op U)) :
    (((pullbackDualSheafIso g N hN).hom.val.app (op (g ⁻¹ᵁ U))
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
              (dualSheaf N)).val.app (op U) s)).app
          (op (Over.mk (𝟙 (g ⁻¹ᵁ U))))).hom
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) m) =
      (g.app U).hom ((s.app (op (Over.mk (𝟙 U)))).hom m) :=
  (DCAG.Chow.pullbackDualMap_eval g N (g ⁻¹ᵁ U) _ _).trans
    (DCAG.Chow.pullbackEvaluation_unit_tmul g N U s m)

end DCAG.FundamentalGroup
