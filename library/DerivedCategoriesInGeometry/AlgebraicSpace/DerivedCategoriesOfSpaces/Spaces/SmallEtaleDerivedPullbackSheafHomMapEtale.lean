/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackSheafHomMapEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ToposPullbackData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleKFlat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjointBaseChangeAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedBaseChangeComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import Preliminaries.Categories.Adjunction.PullbackInternalHomLeftAdjoint
public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDualGlobalFunctoriality
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackProjectionFormula
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality

/-!
# The pullback of derived internal Homs along an étale morphism

Let `a : X' ⟶ X` be an étale morphism of algebraic spaces. The extension by zero `a_!` is exact, so
`a_! ⊣ La^*` on derived categories. By the Yoneda lemma `La^* RHom(M, K) ⟶ RHom(La^* M, La^* K)` is
an isomorphism if the maps `a_!(Z ⊗^L La^* M) ⟶ a_! Z ⊗^L M` are, and these are isomorphisms if the
corresponding maps of modules are.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedLowerShriekAdjunction`: the adjunction `a_! ⊣ La^*`.
* `AlgebraicGeometry.Space.smallEtaleDerivedLowerShriekProjectionMap`: the map `a_!(Z ⊗^L La^* M) ⟶
  a_! Z ⊗^L M`.
* `AlgebraicGeometry.Space.etaleModuleLowerShriekProjectionMap`: the map for modules.

## Main results

* `isIso_smallEtaleDerivedPullbackSheafHomMap_of_isIso_etaleModuleLowerShriekProjectionMap`: the
  criterion.

## References

* [Stacks Project, Tag 08JF](https://stacks.math.columbia.edu/tag/08JF)
* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

/- The standard model of the derived category: the derived functors this file uses (derived
pullback, pushforward, tensor product and internal Hom on ringed sites and topoi) are stated
on it, so the statements here must be too. -/
attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' : AlgebraicSpaces B S hS}

/-- The extension by zero `a_!` along an étale morphism on derived categories. -/
abbrev smallEtaleDerivedLowerShriek (a : X' ⟶ X) (ha : IsEtale B S hS a.hom) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X')) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  (etaleModuleLowerShriek B S hS a ha).mapDerivedCategory

/-- The extension by zero along an étale morphism `a` is left adjoint to `La^*`. -/
def smallEtaleDerivedLowerShriekAdjunction (a : X' ⟶ X) (ha : IsEtale B S hS a.hom) :
    smallEtaleDerivedLowerShriek a ha ⊣ smallEtaleDerivedModulePullback B S hS a :=
  (etaleModuleLowerShriekAdjunction B S hS a ha).mapDerivedCategory.ofNatIsoRight
    (smallEtaleDerivedModulePullbackIsoEtale B S hS a ha).symm

/-- The map `a_!(Z ⊗^L La^* M) ⟶ a_! Z ⊗^L M` for an étale morphism `a`. -/
abbrev smallEtaleDerivedLowerShriekProjectionMap (a : X' ⟶ X) (ha : IsEtale B S hS a.hom)
    (Z : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X')))
    (M : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedLowerShriek a ha).obj
        (((smallEtaleDerivedTensor B S hS X').obj Z).obj
          ((smallEtaleDerivedModulePullback B S hS a).obj M)) ⟶
      ((smallEtaleDerivedTensor B S hS X).obj ((smallEtaleDerivedLowerShriek a ha).obj Z)).obj M :=
  PullbackInternalHom.leftAdjointProjectionMap (smallEtaleDerivedLowerShriekAdjunction a ha)
    (smallEtaleDerivedTensor B S hS X) (smallEtaleDerivedTensor B S hS X')
    (smallEtaleDerivedPullbackTensorIso a) Z M

/-- Let `a` be étale. If `a_!(Z ⊗^L La^* M) ⟶ a_! Z ⊗^L M` is an isomorphism for every `Z`, then
`La^* RHom(M, K) ⟶ RHom(La^* M, La^* K)` is an isomorphism for every `K`. -/
theorem isIso_smallEtaleDerivedPullbackSheafHomMap_of_isIso_projectionMap
    (a : X' ⟶ X) (ha : IsEtale B S hS a.hom)
    (M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hp : ∀ Z, IsIso (smallEtaleDerivedLowerShriekProjectionMap a ha Z M)) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap a M K) := by
  rw [smallEtaleDerivedPullbackSheafHomMap_eq]
  exact PullbackInternalHom.isIso_pullbackHomMap_of_isIso_leftAdjointProjectionMap
    (smallEtaleDerivedLowerShriekAdjunction a ha) _ _ _ _ _ _ _ M K hp

/-- The map `a_!(A ⊗ a^* M) ⟶ a_! A ⊗ M` of modules for an étale morphism `a`. -/
abbrev etaleModuleLowerShriekProjectionMap (a : X' ⟶ X) (ha : IsEtale B S hS a.hom)
    (A : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X'))
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :
    (etaleModuleLowerShriek B S hS a ha).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor (smallEtaleRingedTopos B S hS X').O).obj A).obj
          ((etaleModulePullback.{u, u} B S hS a ha).obj M)) ⟶
      ((DCAG.SheafOfModules.Tensor.sheafTensor (smallEtaleRingedTopos B S hS X).O).obj
        ((etaleModuleLowerShriek B S hS a ha).obj A)).obj M :=
  PullbackInternalHom.leftAdjointProjectionMap (etaleModuleLowerShriekAdjunction B S hS a ha)
    (DCAG.SheafOfModules.Tensor.sheafTensor (smallEtaleRingedTopos B S hS X).O)
    (DCAG.SheafOfModules.Tensor.sheafTensor (smallEtaleRingedTopos B S hS X').O)
    (DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackTensorIsoOfIso
      (smallEtaleRingedToposHom B S hS a)
      (pullbackModulesIsoModulePullback B S hS a ≪≫
        modulePullbackIsoEtaleModulePullback B S hS a ha))
    A M

/-- If the maps `a_!(A ⊗ a^* M) ⟶ a_! A ⊗ M` are isomorphisms for all modules `A` and `M`, then so
are the maps `a_!(Z ⊗^L La^* M) ⟶ a_! Z ⊗^L M` for all complexes `Z` and `M`. -/
theorem isIso_smallEtaleDerivedLowerShriekProjectionMap (a : X' ⟶ X) (ha : IsEtale B S hS a.hom)
    (hπ : ∀ A M, IsIso (etaleModuleLowerShriekProjectionMap a ha A M))
    (Z : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X')))
    (M : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    IsIso (smallEtaleDerivedLowerShriekProjectionMap a ha Z M) :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.isIso_leftAdjointProjectionMap_mapDerivedCategory
    (hGa := etaleModulePullback_additive B S hS a ha)
    (hGl := preservesFiniteLimits_etaleModulePullback B S hS a ha)
    (hGc := preservesFiniteColimits_etaleModulePullback B S hS a ha)
    (hEa := etaleModuleLowerShriek_additive B S hS a ha)
    (hEl := inferInstanceAs (PreservesFiniteLimits (etaleModuleLowerShriek B S hS a ha)))
    (hEc := inferInstanceAs (PreservesFiniteColimits (etaleModuleLowerShriek B S hS a ha)))
    (smallEtaleRingedToposHom B S hS a)
    (pullbackModulesIsoModulePullback B S hS a ≪≫ modulePullbackIsoEtaleModulePullback B S hS a ha)
    (smallEtaleDerivedTensorProduct B S hS X') (smallEtaleDerivedTensorProduct B S hS X)
    (etaleModuleLowerShriekAdjunction B S hS a ha) hπ Z M

/-- If the maps `a_!(A ⊗ a^* M) ⟶ a_! A ⊗ M` are isomorphisms for all modules `A` and `M`, then
`La^* RHom(M, K) ⟶ RHom(La^* M, La^* K)` is an isomorphism for all complexes `M` and `K`. -/
theorem isIso_smallEtaleDerivedPullbackSheafHomMap_of_isIso_etaleModuleLowerShriekProjectionMap
    (a : X' ⟶ X) (ha : IsEtale B S hS a.hom)
    (hπ : ∀ A M, IsIso (etaleModuleLowerShriekProjectionMap a ha A M))
    (M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap a M K) :=
  isIso_smallEtaleDerivedPullbackSheafHomMap_of_isIso_projectionMap a ha M K
    (fun Z => isIso_smallEtaleDerivedLowerShriekProjectionMap a ha hπ Z M)

end AlgebraicGeometry.Space

end
