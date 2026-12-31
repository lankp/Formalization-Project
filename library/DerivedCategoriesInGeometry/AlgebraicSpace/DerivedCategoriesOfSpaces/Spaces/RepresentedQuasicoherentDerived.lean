/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedQuasicoherentDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineSectionsComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.FppfDescent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.StructureSheafComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.DirectSums
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexSyntomicDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Preliminaries.Categories.Pullback
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.LimitsOfSchemes.SituationProjective
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeAbsolute
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The category `D_QCoh` of a scheme and of the algebraic space it represents

Let `T` be a scheme. The categories `D_QCoh` of the scheme `T` and of the algebraic space `T` are
equivalent.

## Main definitions

* `AlgebraicGeometry.Space.representedQuasicoherentDerivedEquivalence`: the equivalence.

## References

* [Stacks Project, Tag 0CSW](https://stacks.math.columbia.edu/tag/0CSW)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (T : BigFppfOver B S hS)

/-- A complex on the small étale site of the scheme `T` has quasi-coherent cohomology if and only if
the corresponding complex on the small étale site of the algebraic space `T` does. -/
theorem derivedCategoryB_representedDerivedModuleEquivalence_functor_obj_iff
    (K : DerivedCategory (SheafOfModules.{u} (representedSchemeStructureSheaf B S hS T))) :
    DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          (representedStructureRingSheaf B S hS T))
        ((representedDerivedModuleEquivalence B S hS T).functor.obj K) ↔
      DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          (representedSchemeStructureSheaf B S hS T)) K := by
  refine forall_congr' fun n => ?_
  let e := (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (representedSmallEtaleModuleEquivalence B S hS T).functor n).app K
  exact ((SheafOfModules.isQuasicoherentOnSite _).prop_iff_of_iso e).trans
    (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS T _)

/-- The categories `D_QCoh` of the small étale sites of the scheme `T` and of the algebraic space
`T` are equivalent. -/
def representedSmallEtaleDerivedQcohEquivalence :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          (representedSchemeStructureSheaf B S hS T))).FullSubcategory ≌
      QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj T)
        (isAlgebraicSpace_yoneda B S hS T) :=
  @Equivalence.congrFullSubcategory _ _ _ _ _ _
    (representedDerivedModuleEquivalence B S hS T)
    ⟨fun e hX n => (SheafOfModules.isQuasicoherentOnSite _).prop_of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e) (hX n)⟩
    (funext fun K => propext
      (derivedCategoryB_representedDerivedModuleEquivalence_functor_obj_iff B S hS T K))

/-- The categories `D_QCoh` of the scheme `T` and of the algebraic space `T` are equivalent. -/
def representedQuasicoherentDerivedEquivalence :
    AlgebraicGeometry.QuasicoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj T) ≌
      QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj T)
        (isAlgebraicSpace_yoneda B S hS T) :=
  (_root_.AlgebraicGeometry.SmallEtale.derivedAssociatedModuleEquivalenceQcoh
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property).trans
    (representedSmallEtaleDerivedQcohEquivalence B S hS T)

/-- The functor of `representedQuasicoherentDerivedEquivalence` is `ε^*`, for the morphism `ε` from
the small étale to the Zariski site. -/
def representedQuasicoherentDerivedEquivalenceFunctorObjIso
    (K : AlgebraicGeometry.QuasicoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj T)) :
    ((representedQuasicoherentDerivedEquivalence B S hS T).functor.obj K).obj ≅
      (representedDerivedAssociatedModule B S hS T).obj K.obj :=
  (DCAG.DerivedQCoh.mapDerivedCategoryCompIso
    (_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
    (representedSmallEtaleModuleEquivalence B S hS T).functor
    (_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⋙
        (representedSmallEtaleModuleEquivalence B S hS T).functor)
    (Iso.refl _)).app K.obj

end AlgebraicGeometry.Space

end
