/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/ExternalTensorBox.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.FiniteLocallyFreeBiproduct
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.FlatDegreewise
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorDegreeZero
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.ModulesOnSites.Sheaf.FreeTensorFree
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Perfect.ResolutionProperty
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DerivedTwist
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualPullback
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import SchemeTheory.PropertiesOfSchemes.RestrictFree
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving

/-!
# Derived pullback and derived tensor product of modules in degree zero

## Main definitions

* `AlgebraicGeometry.derivedPullbackSingleIsoOfIsFlat`: `L p^*(ℱ[0]) ≅ (p^*ℱ)[0]` for flat `p`.
* `AlgebraicGeometry.dtenSingleIsoOfIsFlat`: `A[0] ⊗^𝐋 L[0] ≅ (A ⊗ L)[0]` for flat `L`.

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-- The derived pullback along a flat morphism of a module in degree zero is the pullback in
degree zero: `L p^*(ℱ[0]) ≅ (p^*ℱ)[0]`, naturally in `ℱ`. -/
def derivedPullbackSingleIsoOfIsFlat {V W : Scheme.{u}} (p : V ⟶ W)
    (hp : AlgebraicGeometry.IsFlat p.toLRSHom.toShHom) :
    DerivedCategory.singleFunctor W.Modules 0 ⋙ derivedPullback p ≅
      Scheme.Modules.pullback p ⋙ DerivedCategory.singleFunctor V.Modules 0 :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQh _ 0) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.singleFunctor _ 0)
      (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackComparisonIsoOfIsFlat _ hp) ≪≫
    DCAG.DerivedFunctor.mapSingleQhIso (modulePullback p.toLRSHom.toShHom) 0

/-- The twist of a complex by a flat module is computed termwise: `Q(P) ⊗^𝐋 L[0] ≅ Q(P ⊗ L)` for a
flat `L` ([Stacks, Tag 06YQ]). -/
def derivedTwistQIsoOfIsFlat {W : Scheme.{u}} (P : CochainComplex W.Modules ℤ) (L : W.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := W.sheaf) L) :
    DCAG.Chow.derivedTwist (DerivedCategory.Q.obj P) L ≅
      DerivedCategory.Q.obj (DCAG.Chow.twistComplex P L) :=
  (canonicalDerivedTensorProduct W.sheaf).comparisonRight P (DCAG.Chow.singleZero L)
      (DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat W.sheaf L hL 0) ≪≫
    DerivedCategory.Q.mapIso (CochainComplex.KFlatBifunctor.totalSingleIso
      (DCAG.SheafOfModules.Tensor.sheafTensor W.toRingedSpace.sheaf) P L)

/-- The derived tensor product with a flat module in degree zero is the tensor product in
degree zero: `A[0] ⊗^𝐋 L[0] ≅ (A ⊗ L)[0]` for a flat `L`. -/
def dtenSingleIsoOfIsFlat {W : Scheme.{u}} (A L : W.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := W.sheaf) L) :
    ((derivedTensorProductFunctor W.sheaf).obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj A)).obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj L) ≅
      (DerivedCategory.singleFunctor W.Modules 0).obj ((DCAG.Chow.twistFunctor L).obj A) :=
  ((derivedTensorProductFunctor W.sheaf).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ W.Modules 0).app A)).app _ ≪≫
    ((derivedTensorProductFunctor W.sheaf).obj _).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ W.Modules 0).app L) ≪≫
    derivedTwistQIsoOfIsFlat _ L hL ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
        (DCAG.Chow.twistFunctor L) (ComplexShape.up ℤ) 0).app A) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ W.Modules 0).app _).symm

end AlgebraicGeometry
