/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/BottomRankStratumExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.UnitEndomorphisms
public import Preliminaries.Categories.Limits.BiproductMatrixFunctor
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteCoproductLargeValued
public import Mathlib.AlgebraicGeometry.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EffectiveEtaleDescent
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ImmersionEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.LocalAtTarget
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import Mathlib.Algebra.Category.Ring.Constructions
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.SetTheory.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionAffine
public import Preliminaries.DerivedCategories.RightExactHomologyComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseOpenChartSubspace
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeLocality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.BottomRankStratum
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOfSize
public import Preliminaries.CohomologyOnSites.TorAmplitude.BoundedBelowFlatRepresentative
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedIsoLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import Preliminaries.Categories.Preadditive.RetractsOfFiniteFree
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.ElementarySplitting
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.TrivialSummands
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.HomEquations
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.PrincipalNeighbourhood
public import Preliminaries.MoreOnAlgebra.Perfect.Saturation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.SingleDegreeFibre
public import Preliminaries.MoreOnAlgebra.ExtendScalars.IndependentUniverses

/-!
# The bottom rank stratum of a perfect complex on an algebraic space

Let `E` be a perfect object of `D(𝒪_X)` of Tor amplitude in `[a, b]` on an algebraic space `X`
and let `r ≥ 0`. The subfunctor of `X` of the morphisms universally of bottom rank `r` is a
locally closed subspace of finite presentation: on an affine étale chart carrying a bottom model
with matrix `A` it is `V(Fit_{r-1}(C_A)) ∩ D(Fit_r(C_A))`. This is Stacks 0D21,
`AlgebraicGeometry.Space.BottomRankLocus.exists_isBottomRankStratum_isFinitePresentation`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.BottomRankLocus

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
  {E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))}
  {a : ℤ} {r : ℕ}

/-- A chart lift as in `AlgebraicGeometry.Space.exists_smallEtale_chart_lift`, through an affine
chart. -/
theorem exists_affine_smallEtale_chart_lift {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (V : SmallEtale B S hS X.1) (y : points B S hS Y.1)
    (hy : pointsMap B S hS Y.1 f.hom y ∈
      Set.range (pointsMap B S hS (yoneda.obj V.1.left) V.1.hom)) :
    ∃ (W : SmallEtale B S hS Y.1) (k : W.1.left ⟶ V.1.left),
      y ∈ Set.range (pointsMap B S hS (yoneda.obj W.1.left) W.1.hom) ∧
        IsAffine (chartScheme W) ∧
        chartToSpace B S hS Y W ≫ f = representedSpaceMap B S hS k ≫ chartToSpace B S hS X V := by
  obtain ⟨W, k, ⟨w, rfl⟩, hk⟩ := exists_smallEtale_chart_lift B S hS Y.2 f.hom V y hy
  obtain ⟨_, ⟨O, hO, rfl⟩, hwO, -⟩ :=
    (chartScheme W).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (pointsToScheme B S hS W.1.left w)) isOpen_univ
  refine ⟨openChart B S hS Y.1 W O, openSubHom _ O ≫ k, ?_, hO, ?_⟩
  · rw [range_pointsMap_openChart]
    exact ⟨w, hwO, rfl⟩
  · refine InducedCategory.hom_ext ?_
    change (yoneda.map (openSubHom _ O) ≫ W.1.hom) ≫ f.hom =
      yoneda.map (openSubHom _ O ≫ k) ≫ V.1.hom
    rw [Functor.map_comp, Category.assoc, Category.assoc, hk]

end AlgebraicGeometry.Space.BottomRankLocus
