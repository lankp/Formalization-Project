/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CountableCohomologyQcqsEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraAffineTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulePushforwardGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenSubobjects
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.SchemeCase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisPushforwardTag
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisRelative
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.AcyclicObject
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsInitialForget
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.BoundedBelowRestriction

public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.Sites.Simplicial.DerivedSystem
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso

/-!
# Countable cohomology over the quasi-compact quasi-separated étale objects of a space

Let `X` be a quasi-compact quasi-separated algebraic space and let `L` be an object of `D(𝒪_X)`
whose cohomology sheaves are quasi-coherent and have countable sets of sections over the affine
schemes étale over `X`. Then `H^i(U, L|_U)` is countable for every quasi-compact quasi-separated
`U` étale over `X` and every `i`. This is the argument of Stacks 0CRU: the affine case is Stacks
0BKZ, and the induction principle of Stacks 08GP, whose step is the Mayer–Vietoris triangle of
Stacks 0CRS, spreads it to every quasi-compact quasi-separated étale object.

All names are in the namespace `AlgebraicGeometry.Space`.

## Main definitions

* `totalRightDerivedIsoMapDerivedCategoryOfExact`: the total right derived functor of an exact
  functor is the functor it induces on derived categories.

## References

* [Stacks Project, Tag 0CRU](https://stacks.math.columbia.edu/tag/0CRU)
* [Stacks Project, Tag 0CRS](https://stacks.math.columbia.edu/tag/0CRS)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The `𝒪_Y`-modules of an algebraic space are Grothendieck abelian at the universe of the
schemes; restated as an instance for the spelling `Y.1`, `Y.2`. -/
local instance isGrothendieckAbelian_modules' (Y : AlgebraicSpaces B S hS) :
    IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS Y.1 Y.2) :=
  isGrothendieckAbelian_modules B S hS Y.1 Y.2

section Exact

variable {A : Type*} [Category* A] [Abelian A] [IsGrothendieckAbelian.{u} A] [EnoughInjectives A]
  [HasDerivedCategory A] {A' : Type*} [Category* A'] [Abelian A'] [HasDerivedCategory A']

/-- The total right derived functor of an exact functor is the functor it induces on derived
categories. -/
def totalRightDerivedIsoMapDerivedCategoryOfExact (F : A ⥤ A') [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    DCAG.DerivedFunctor.totalRightDerived F ≅ F.mapDerivedCategory :=
  letI := Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) F.mapDerivedCategory
    F.mapDerivedCategoryFactorsh
  Functor.rightDerivedUnique _ _
    (DCAG.Cohomology.LerayUnbounded.totalDerivedUnit F) F.mapDerivedCategoryFactorsh.inv
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

end Exact

section Affine

variable {X : AlgebraicSpaces B S hS}

attribute [local instance] enoughInjectives_modules'
  DCAG.Cohomology.HypercohomologyEdge.evaluation_additive

/-- The universe lift of abelian groups is exact. -/
local instance preservesFiniteColimits_uliftFunctor :
    PreservesFiniteColimits AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- The universe lift of abelian groups is exact. -/
local instance preservesFiniteLimits_uliftFunctor :
    PreservesFiniteLimits AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

end Affine

end AlgebraicGeometry.Space

end
