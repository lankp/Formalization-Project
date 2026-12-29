/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatPushforwardBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.ConstructionsOfSchemes.DevissageNoetherian.EmptySupportVanishing
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Comparison
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.StalkExactness
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.InverseSystemsOnASpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import Preliminaries.Categories.Functor.IsIsoMapOfHypothesis
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraicFlatness
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite

/-!
# The complexes of Stacks 0B91, as complexes Stacks 0A1H admits

Let `f : X ⟶ S` be a proper morphism of finite presentation. [Stacks, Tag 0B91] has two
clauses, each asserting two things:

1. if `E ∈ D(𝒪_X)` is perfect and `f` is flat, then `Rf_*E` is a perfect object of `D(𝒪_S)` and
   its formation commutes with arbitrary base change;
2. if `𝒢` is an `𝒪_X`-module of finite presentation, flat over `S`, then `Rf_*𝒢` is a perfect
   object of `D(𝒪_S)` and its formation commutes with arbitrary base change.

The source's proof is one line: both are special cases of [Stacks, Tag 0A1H], clause (1) taken
with `𝒢^•` equal to `𝒪_X` in degree `0` and clause (2) taken with `E = 𝒪_X` and `𝒢^•` equal to
`𝒢` in degree `0`. This file produces the two complexes and proves that each satisfies
`AlgebraicGeometry.FlatProperSupportFinitelyPresented`, the hypothesis of
[Stacks, Tag 0A1H] on `𝒢^•`. The base-change halves of the two clauses are
`AlgebraicGeometry.ProperFlatBaseChange.isIso_derivedBaseChangeMap_of_isPerfect` and
`…ProperFlatBaseChange.isIso_derivedBaseChangeComp_singleDegree_of_isFinitePresentation`.

## Main definitions

* `AlgebraicGeometry.ProperFlatBaseChange.singleDegreeComplex` is an `𝒪_X`-module placed in
  degree zero, as a complex in the spelling `AlgebraicGeometry.Scheme.Modules` of the category
  of `𝒪_X`-modules that the base-change map of [Stacks, Tag 08HY] is written at.

## Main results

* `AlgebraicGeometry.ProperFlatBaseChange.flatProperSupportFinitelyPresented_structure` is its
  instance at `𝒪_X`, for `f` flat.

## References

* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 0A1H](https://stacks.math.columbia.edu/tag/0A1H)
* [Stacks Project, Tag 0A1D](https://stacks.math.columbia.edu/tag/0A1D)
* [Stacks Project, Tag 0B6F](https://stacks.math.columbia.edu/tag/0B6F)
* [Stacks Project, Tag 0CYM](https://stacks.math.columbia.edu/tag/0CYM)
* [Stacks Project, Tag 02N3](https://stacks.math.columbia.edu/tag/02N3)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)
open DCAG.Cohomology.DerivedPullbackTensor (pullbackComplex)
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)

universe u

namespace AlgebraicGeometry.ProperFlatBaseChange

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback StrictlyPerfect.structureSheafOfRings
  StrictlyPerfect.structureModule

/-! ### A module in degree zero -/

/-- An `𝒪_X`-module placed in degree zero, as a complex of `𝒪_X`-modules. This is the complex
`𝒢^•` of [Stacks, Tag 0A1H] in the two cases [Stacks, Tag 0B91] needs, and it is written at
`AlgebraicGeometry.Scheme.Modules`, which is the spelling the base-change map of
[Stacks, Tag 08HY] is carried at. -/
public abbrev singleDegreeComplex {X : Scheme.{u}} (M : X.Modules) :
    CochainComplex X.Modules ℤ :=
  (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj M

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **Every term of `M` in degree zero is flat over `S`** when `M` is: in degree zero the term
is `M` itself, and in every other degree it is a zero object, flat over any base by
`AlgebraicGeometry.isFlatOver_of_isZero`. -/
public theorem isFlatOver_singleDegreeComplex (M : X.Modules)
    (hM : IsFlatOver f.toLRSHom.toShHom M) (i : ℤ) :
    IsFlatOver f.toLRSHom.toShHom ((singleDegreeComplex M).X i) := by
  by_cases hi : i = 0
  · subst hi
    rw [isFlatOver_iff_of_moduleIso f.toLRSHom.toShHom
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) M)]
    exact hM
  · exact isFlatOver_of_isZero f _
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)

end AlgebraicGeometry.ProperFlatBaseChange

end
