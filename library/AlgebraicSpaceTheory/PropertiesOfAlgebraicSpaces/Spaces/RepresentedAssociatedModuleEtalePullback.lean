/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAssociatedModuleEtalePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexSyntomicDescent
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.FaithfullyFlatDescent
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.QuasiIsoFromDerivedIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapDerivedCategorySquare
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedHomTriangle
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback

/-!
# Modules on a scheme and on the algebraic space that it represents

Let `T` be a scheme in the site and `h_T` the algebraic space that it represents. The functor `ε^*`
from `𝒪_T`-modules to modules on the small étale site of `h_T` is exact and commutes with étale
pullback.

## Main definitions

* `AlgebraicGeometry.Space.representedDerivedAssociatedModule`: the functor
  `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})`.
* `AlgebraicGeometry.Space.representedDerivedPullback`: the étale pullback
  `D(𝒪_{h_T}) ⥤ D(𝒪_{h_{T'}})`.
* `AlgebraicGeometry.Space.representedChartDerivedRestriction`: the restriction
  `D(𝒪_X) ⥤ D(𝒪_{h_U})` to an étale chart `U` of an algebraic space `X`.
* `AlgebraicGeometry.Space.representedDerivedAssociatedModulePullbackIso`: `ε^*` commutes with étale
  pullback on derived categories.

## Main results

* `AlgebraicGeometry.Space.exists_representedDerivedAssociatedModule_iso`: every object of
  `D(𝒪_{h_T})` with quasi-coherent cohomology is `ε^* ω` for an object `ω` of `D(𝒪_T)` with
  quasi-coherent cohomology.
* `AlgebraicGeometry.Space.nonempty_iso_of_representedDerivedAssociatedModule_iso`: such an `ω` is
  unique up to isomorphism.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 0E4X](https://stacks.math.columbia.edu/tag/0E4X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe w u

namespace DCAG.Duality

open _root_.AlgebraicGeometry

/-- The cohomology sheaves of a dualizing complex on a locally Noetherian scheme are
quasi-coherent. -/
theorem isQuasicoherent_homology_of_isDualizingComplex {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent :=
  have := isCoherent_homology_of_isDualizingComplex hK i
  SheafOfModules.isQuasicoherent_of_isCoherent _

end DCAG.Duality

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance]
  _root_.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule

section Square

variable {T' T : BigFppfOver B S hS} (g : T' ⟶ T)

/-- Under the equivalences of modules on the small étale sites of `T` and `h_T`, the pullback along
the morphism that `g` represents is the pullback along `g`. -/
def representedModuleEquivalencePullbackSquare :
    (representedSmallEtaleModuleEquivalence B S hS T).functor ⋙
        modulePullback B S hS (representedSpaceMap B S hS g) ≅
      SheafOfModules.pullback.{u} (representedSchemeStructureMapRing B S hS g) ⋙
        (representedSmallEtaleModuleEquivalence B S hS T').functor :=
  Functor.isoWhiskerLeft _ (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (representedSmallEtaleModuleEquivalence B S hS T').counitIso.symm) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft _
      (representedModulePullbackIso B S hS g (relativelyRepresentable_yoneda_map B S hS g))) _ ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _).symm _ ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight
      (representedSmallEtaleModuleEquivalence B S hS T).unitIso.symm _) _ ≪≫
    Functor.isoWhiskerRight (Functor.leftUnitor _) _

variable (hφ : IsEtale B S hS (representedSpaceMap B S hS g).hom)

/-- For `g : T' ⟶ T` étale, the restriction of `ε^* F` to `h_{T'}` is `ε^* g^* F`, naturally in the
`𝒪_T`-module `F`. -/
def representedAssociatedModuleEtalePullbackIso :
    representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T) ⋙
        etaleModulePullback.{u, u} B S hS (representedSpaceMap B S hS g) hφ ≅
      Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g) ⋙
        representedAssociatedModule B S hS T' (isAlgebraicSpace_yoneda B S hS T') :=
  Functor.isoWhiskerLeft _ (modulePullbackIsoEtaleModulePullback B S hS _ hφ).symm ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (representedModuleEquivalencePullbackSquare B S hS g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (_root_.AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso
      (associatedBigEtaleSite B) g.left).symm _ ≪≫
    Functor.associator _ _ _

end Square

section Exact

variable (T : BigFppfOver B S hS) (hF : IsAlgebraicSpace B S hS (yoneda.obj T))

/-- The functor `ε^*` is left exact. -/
instance preservesFiniteLimits_representedAssociatedModule :
    PreservesFiniteLimits (representedAssociatedModule B S hS T hF) :=
  inferInstanceAs (PreservesFiniteLimits
    (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⋙
      (representedSmallEtaleModuleEquivalence B S hS T).functor))

/-- The functor `ε^*` is right exact. -/
instance preservesFiniteColimits_representedAssociatedModule :
    PreservesFiniteColimits (representedAssociatedModule B S hS T hF) :=
  inferInstanceAs (PreservesFiniteColimits
    (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⋙
      (representedSmallEtaleModuleEquivalence B S hS T).functor))

end Exact

attribute [local instance] AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat
  AlgebraicGeometry.preservesFiniteColimits_modulesPullback
    AlgebraicGeometry.Scheme.Modules.instAdditivePullback
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

attribute [local instance 10000] HasDerivedCategory.standard

section Derived

/-- The functor `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` induced by the exact functor `ε^*` of modules. -/
def representedDerivedAssociatedModule (T : BigFppfOver B S hS) :
    DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules ⥤
      DerivedCategory (Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)) :=
  (representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)).mapDerivedCategory

variable {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
  (hφ : IsEtale B S hS (representedSpaceMap B S hS g).hom)

/-- The étale pullback `D(𝒪_{h_T}) ⥤ D(𝒪_{h_{T'}})` along the morphism that `g : T' ⟶ T`
represents. -/
def representedDerivedPullback :
    DerivedCategory (Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)) ⥤
      DerivedCategory (Modules.{u, u} B S hS (yoneda.obj T') (isAlgebraicSpace_yoneda B S hS T')) :=
  haveI := etaleModulePullback_additive.{u, u} B S hS (representedSpaceMap B S hS g) hφ
  haveI := preservesFiniteLimits_etaleModulePullback B S hS (representedSpaceMap B S hS g) hφ
  haveI := preservesFiniteColimits_etaleModulePullback B S hS (representedSpaceMap B S hS g) hφ
  (etaleModulePullback.{u, u} B S hS (representedSpaceMap B S hS g) hφ).mapDerivedCategory

variable [Flat ((BigFppfOver.toScheme B S hS).map g)]

/-- For `g : T' ⟶ T` flat such that the morphism it represents is étale, the restriction of `ε^* ω`
to `h_{T'}` is `ε^* Lg^* ω`, naturally in `ω` in `D(𝒪_T)`. -/
def representedDerivedAssociatedModulePullbackIso :
    representedDerivedAssociatedModule B S hS T ⋙ representedDerivedPullback B S hS g hφ ≅
      derivedPullback ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom ⋙
        representedDerivedAssociatedModule B S hS T' :=
  haveI := etaleModulePullback_additive.{u, u} B S hS (representedSpaceMap B S hS g) hφ
  haveI := preservesFiniteLimits_etaleModulePullback B S hS (representedSpaceMap B S hS g) hφ
  haveI := preservesFiniteColimits_etaleModulePullback B S hS (representedSpaceMap B S hS g) hφ
  let e₁ : representedDerivedAssociatedModule B S hS T ⋙ representedDerivedPullback B S hS g hφ ≅
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).mapDerivedCategory ⋙
        representedDerivedAssociatedModule B S hS T' :=
    Functor.mapDerivedCategorySquareIso (representedAssociatedModuleEtalePullbackIso B S hS g hφ)
  let e₂ : (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).mapDerivedCategory ≅
      derivedPullback ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom :=
    (Scheme.Modules.derivedPullbackIsoMapDerivedCategory ((BigFppfOver.toScheme B S hS).map g)).symm
  e₁ ≪≫ Functor.isoWhiskerRight e₂ (representedDerivedAssociatedModule B S hS T')

end Derived

section Chart

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The restriction `D(𝒪_X) ⥤ D(𝒪_{h_U})` to an étale chart `φ : h_U ⟶ X`. -/
def representedChartDerivedRestriction (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : IsEtale B S hS φ) :
    DerivedCategory (Modules.{u, u} B S hS X hX) ⥤
      DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) :=
  haveI := etaleModulePullback_additive.{u, u} B S hS
    (ObjectProperty.homMk φ : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
      AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩) hφ
  haveI := preservesFiniteLimits_etaleModulePullback B S hS
    (ObjectProperty.homMk φ : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
      AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩) hφ
  haveI := preservesFiniteColimits_etaleModulePullback B S hS
    (ObjectProperty.homMk φ : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
      AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩) hφ
  (etaleModulePullback.{u, u} B S hS
    (ObjectProperty.homMk φ : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
      AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩) hφ).mapDerivedCategory

/-- The restriction to an étale chart `h_U ⟶ X` followed by the pullback along `q : W ⟶ U` is the
restriction to the chart `h_W ⟶ h_U ⟶ X`. -/
def representedChartDerivedRestrictionCompIso {U W : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X)
    (hφ : IsEtale B S hS φ) (q : W ⟶ U)
    (hq : IsEtale B S hS (representedSpaceMap B S hS q).hom)
    (hχ : IsEtale B S hS (yoneda.map q ≫ φ)) :
    representedChartDerivedRestriction B S hS hX W (yoneda.map q ≫ φ) hχ ≅
      representedChartDerivedRestriction B S hS hX U φ hφ ⋙
        representedDerivedPullback B S hS q hq :=
  let f : (⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩ : AlgebraicSpaces B S hS) ⟶
      ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ := representedSpaceMap B S hS q
  let g : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) ⟶
      ⟨X, hX⟩ := ObjectProperty.homMk φ
  haveI := etaleModulePullback_additive.{u, u} B S hS f hq
  haveI := preservesFiniteLimits_etaleModulePullback B S hS f hq
  haveI := preservesFiniteColimits_etaleModulePullback B S hS f hq
  haveI := etaleModulePullback_additive.{u, u} B S hS g hφ
  haveI := preservesFiniteLimits_etaleModulePullback B S hS g hφ
  haveI := preservesFiniteColimits_etaleModulePullback B S hS g hφ
  let h : (⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩ : AlgebraicSpaces B S hS) ⟶
      ⟨X, hX⟩ := ObjectProperty.homMk (yoneda.map q ≫ φ)
  haveI := etaleModulePullback_additive.{u, u} B S hS h hχ
  haveI := preservesFiniteLimits_etaleModulePullback B S hS h hχ
  haveI := preservesFiniteColimits_etaleModulePullback B S hS h hχ
  (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
    ((etaleModulePullbackCompIso B S hS f g hq hφ hχ).symm :
        etaleModulePullback.{u, u} B S hS h hχ ≅ _)) ≪≫
    (DCAG.DerivedFunctor.mapDerivedCategoryCompIso
      (etaleModulePullback.{u, u} B S hS g hφ) (etaleModulePullback.{u, u} B S hS f hq)).symm

end Chart

section Equivalence

variable (T : BigFppfOver B S hS)

/-- The equivalence of modules on the small étale sites of `T` and `h_T` is additive. -/
instance additive_representedSmallEtaleModuleEquivalence_functor :
    (representedSmallEtaleModuleEquivalence B S hS T).functor.Additive :=
  inferInstanceAs (representedModulePushforward B S hS T).Additive

/-- The equivalence of the derived categories of modules on the small étale sites of `T` and
`h_T`. -/
abbrev representedDerivedModuleEquivalence :=
  CategoryTheory.Equivalence.mapDerivedCategory
    (representedSmallEtaleModuleEquivalence B S hS T)

private instance additive_associatedModule_comp_representedEquivalence :
    (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⋙
        (representedSmallEtaleModuleEquivalence B S hS T).functor).Additive :=
  additive_representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)

private instance preservesFiniteLimits_associatedModule_comp_representedEquivalence :
    PreservesFiniteLimits (_root_.AlgebraicGeometry.SmallEtale.associatedModule
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⋙
        (representedSmallEtaleModuleEquivalence B S hS T).functor) :=
  preservesFiniteLimits_representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)

private instance preservesFiniteColimits_associatedModule_comp_representedEquivalence :
    PreservesFiniteColimits (_root_.AlgebraicGeometry.SmallEtale.associatedModule
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⋙
        (representedSmallEtaleModuleEquivalence B S hS T).functor) :=
  preservesFiniteColimits_representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)

/-- The object of `D(T_étale, 𝒪)` that corresponds to an object of `D(𝒪_{h_T})` with quasi-coherent
cohomology has quasi-coherent cohomology. -/
private theorem derivedCategoryB_inverse_obj
    (M : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)))
    (hM : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj T)
          (isAlgebraicSpace_yoneda B S hS T)).O))) M) :
    DerivedCategoryB.derivedCategoryB
      (_root_.AlgebraicGeometry.SmallEtale.qcohOnSite (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
      ((representedDerivedModuleEquivalence B S hS T).inverse.obj M) := fun n ↦ by
  let M' := (representedDerivedModuleEquivalence B S hS T).inverse.obj M
  have e : (representedSmallEtaleModuleEquivalence B S hS T).functor.obj
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u} (representedSchemeStructureSheaf B S hS T)) n).obj M') ≅
      (DerivedCategory.homologyFunctor
        (Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)) n).obj M :=
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
        (representedSmallEtaleModuleEquivalence B S hS T).functor n).app M').symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso
        ((representedDerivedModuleEquivalence B S hS T).counitIso.app M)
  exact (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS T _).mp
    (SheafOfModules.IsQuasicoherentOnSite.of_iso e.symm (hM n))

/-- Every object of `D(𝒪_{h_T})` with quasi-coherent cohomology is `ε^* ω` for an object `ω` of
`D(𝒪_T)` with quasi-coherent cohomology. -/
theorem exists_representedDerivedAssociatedModule_iso
    (M : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)))
    (hM : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj T)
          (isAlgebraicSpace_yoneda B S hS T)).O))) M) :
    ∃ ω : DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj ω).IsQuasicoherent) ∧
        Nonempty ((representedDerivedAssociatedModule B S hS T).obj ω ≅ M) := by
  have := _root_.AlgebraicGeometry.SmallEtale.derivedAssociatedModule_isEquivalence.{u + 1}
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property
  obtain ⟨ω₀, ⟨e₀⟩⟩ : ∃ ω₀, Nonempty
      ((_root_.AlgebraicGeometry.SmallEtale.derivedAssociatedModule.{u + 1}
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property).obj ω₀ ≅
        ⟨_, derivedCategoryB_inverse_obj B S hS T M hM⟩) :=
    ⟨_, ⟨Functor.objObjPreimageIso _ _⟩⟩
  refine ⟨ω₀.obj, ω₀.property, ⟨?_⟩⟩
  exact (DCAG.DerivedFunctor.mapDerivedCategoryCompIso
      (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
      (representedSmallEtaleModuleEquivalence B S hS T).functor).symm.app
        (show DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules from ω₀.obj) ≪≫
    (representedDerivedModuleEquivalence B S hS T).functor.mapIso
      ((ObjectProperty.ι _).mapIso e₀) ≪≫
    (representedDerivedModuleEquivalence B S hS T).counitIso.app M

/-- Objects of `D(𝒪_T)` with quasi-coherent cohomology are isomorphic if their images under
`ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` are. -/
theorem nonempty_iso_of_representedDerivedAssociatedModule_iso
    (ω ω' : DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hω : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj ω).IsQuasicoherent)
    (hω' : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj ω').IsQuasicoherent)
    (e : (representedDerivedAssociatedModule B S hS T).obj ω ≅
      (representedDerivedAssociatedModule B S hS T).obj ω') :
    Nonempty (ω ≅ ω') := by
  have := _root_.AlgebraicGeometry.SmallEtale.derivedAssociatedModule_isEquivalence.{u + 1}
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property
  let c := DCAG.DerivedFunctor.mapDerivedCategoryCompIso
      (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
      (representedSmallEtaleModuleEquivalence B S hS T).functor
  let e₁ := c.app ω ≪≫ e ≪≫ c.symm.app ω'
  let e₂ := (representedDerivedModuleEquivalence B S hS T).fullyFaithfulFunctor.preimageIso e₁
  let ω₀ : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf)).FullSubcategory :=
    ⟨ω, hω⟩
  let ω₀' : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf)).FullSubcategory :=
    ⟨ω', hω'⟩
  let F := _root_.AlgebraicGeometry.SmallEtale.derivedAssociatedModule.{u + 1}
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property
  let e₃ : F.obj ω₀ ≅ F.obj ω₀' := (ObjectProperty.fullyFaithfulι _).preimageIso e₂
  exact ⟨(ObjectProperty.ι _).mapIso ((Functor.FullyFaithful.ofFullyFaithful F).preimageIso e₃)⟩

end Equivalence

end AlgebraicGeometry.Space
