/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedQuasicoherentDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexSyntomicDescent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.DirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineSectionsComparison
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.DerivedPullback09US
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.StructureSheafComparison
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.FppfDescent
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Preliminaries.Categories.Pullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback

/-!
# `D_QCoh` of a representable algebraic space and the complex `E|_U`

Let `T` be an object of the big fppf site over a scheme `S`, with underlying scheme `T₀`.  The
second sentence of Remark 0CSW says that an object of `D_QCoh` of the algebraic space
`yoneda.obj T` is the pullback of a unique object of `D_QCoh(𝒪_{T₀})`, by Stacks 071Q.  This file
constructs that comparison and shows that the complex `E|_U` it defines on an étale chart is
compatible with passing to a finer chart.

## Main definitions

* `AlgebraicGeometry.Space.representedQuasicoherentDerivedEquivalence`: the equivalence
  `D_QCoh(𝒪_{T₀}) ≌ D_QCoh(yoneda.obj T)`, Stacks 071Q for `T₀`
  (`AlgebraicGeometry.SmallEtale.derivedAssociatedModuleEquivalenceQcoh`) followed by the
  identification of the small étale site of `T₀` with that of `yoneda.obj T`.

## Implementation notes

The compatibility with a finer chart is reflected from the represented algebraic spaces: both
sides become isomorphic after `ε^*`, by the commutation of `ε^*` with étale pullback
(`AlgebraicGeometry.Space.representedDerivedAssociatedModulePullbackIso`) and of chart
restriction with composition (`AlgebraicGeometry.Space.representedChartDerivedRestrictionCompIso`),
and `ε^*` reflects isomorphisms between complexes with quasi-coherent cohomology by Stacks 071Q
(`AlgebraicGeometry.Space.nonempty_iso_of_representedDerivedAssociatedModule_iso`).

The global instance `DCAG.Cohomology.SiteModules.moduleSheavesAbelian` is switched off: it
answers `Abelian` for these categories of modules at a universe join that is never the module
universe `u`, and leaves the universe constraint unsolvable.

## References

* [Stacks Project, Tag 0CSW](https://stacks.math.columbia.edu/tag/0CSW)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (T : BigFppfOver B S hS)

/-- A complex on the small étale site of the scheme underlying `T` has quasi-coherent cohomology
exactly when the complex it becomes on the small étale site of `yoneda.obj T` has. -/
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

/-- The derived equivalence of the two small étale sites restricts to the complexes with
quasi-coherent cohomology. -/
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

/-- **`D_QCoh` of a representable algebraic space is `D_QCoh` of the representing scheme.** -/
def representedQuasicoherentDerivedEquivalence :
    AlgebraicGeometry.QuasicoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj T) ≌
      QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj T)
        (isAlgebraicSpace_yoneda B S hS T) :=
  (_root_.AlgebraicGeometry.SmallEtale.derivedAssociatedModuleEquivalenceQcoh
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property).trans
    (representedSmallEtaleDerivedQcohEquivalence B S hS T)

/-- The functor of `representedQuasicoherentDerivedEquivalence`, read on underlying objects, is
the derived associated-module functor `ε^*` of the represented algebraic space. -/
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
