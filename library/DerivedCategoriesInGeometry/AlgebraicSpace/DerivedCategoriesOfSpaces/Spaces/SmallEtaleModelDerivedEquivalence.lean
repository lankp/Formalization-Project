/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModelDerivedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Perfect.PerfectnessAlongAnEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.DerivedQCoh.DerivedEquivalence
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import SchemeTheory.TopologiesOnSchemes.SiteEquivalenceTensor

/-!
# The derived category of an algebraic space on a small model of its site

The small étale site of an algebraic space `X` is equivalent to a site whose objects, morphisms and
structure sheaf lie in one universe, its model.  The derived category `D(𝒪_X)` is equivalent to that
of modules on the model.  The equivalence commutes with derived tensor products and preserves
perfect objects.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence`: the equivalence of derived categories
* `AlgebraicGeometry.Space.smallEtaleModelRingedSiteHom`: the morphism from the model to the small
  étale site
* `AlgebraicGeometry.Space.smallEtaleModelDerivedPullbackIso`: its derived pullback is the
  equivalence
* `AlgebraicGeometry.Space.smallEtaleModelDerivedTensorIso`

## Main results

* `AlgebraicGeometry.Space.isPerfect_smallEtaleModelDerivedEquivalence_functor_obj`
* `AlgebraicGeometry.Space.isPerfect_smallEtaleModelDerivedEquivalence_inverse_obj`

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable (X : AlgebraicSpaces B S hS)

/-- The equivalence of `𝒪_X`-modules with modules on the model of the small étale site of `X`. -/
abbrev smallEtaleModelModulesEquivalence :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) ≌
      SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O) :=
  modulesEquivModelModules B S hS X.1 X.2

/-- The equivalence of `𝒪_X`-modules with modules on the model is additive. -/
instance smallEtaleModelModulesEquivalence_functor_additive :
    (smallEtaleModelModulesEquivalence B S hS X).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The equivalence of `D(𝒪_X)` with the derived category of modules on the model. -/
def smallEtaleModelDerivedEquivalence :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ≌
      DerivedCategory (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O)) :=
  CategoryTheory.Equivalence.mapDerivedCategory (smallEtaleModelModulesEquivalence B S hS X)

/-- The morphism of ringed sites from the model to the small étale site of `X`. -/
def smallEtaleModelRingedSiteHom :
    RingedSite.HomGeneral (smallEtaleModelRingedSite B S hS X.1 X.2)
      (smallEtaleRingedSite B S hS X.1 X.2) :=
  letI : ∀ x, HasInitial (StructuredArrow x (smallEtaleModelEquivalence B S hS X.1).inverse.op) :=
    isRightAdjoint_iff_hasInitial_structuredArrow.1 inferInstance
  letI : ∀ x, HasLimitsOfShape
      (StructuredArrow x (smallEtaleModelEquivalence B S hS X.1).inverse.op) (Type u) :=
    fun _ ↦ ⟨fun _ ↦ inferInstance⟩
  letI : IsMorphismOfSites.{u} (smallEtaleModelEquivalence B S hS X.1).inverse
      (SmallEtale.topology B S hS X.1) (smallEtaleModelTopology B S hS X.1) :=
    IsMorphismOfSites.ofIsDenseSubsite _
  DCAG.SheafOfModules.reindexRingedSiteHom (smallEtaleModelTopology B S hS X.1)
    (smallEtaleModelEquivalence B S hS X.1) (structureSheaf B S hS X.1 X.2)

/-- The morphism of ringed topoi from the model to the small étale site of `X`. -/
abbrev smallEtaleModelRingedToposHom :
    RingedToposHom (smallEtaleModelRingedSite B S hS X.1 X.2).toRingedTopos
      (smallEtaleRingedTopos B S hS X) :=
  (smallEtaleModelRingedSiteHom B S hS X).toRingedToposHom

/-- The direct image of modules from the model to the small étale site is the inverse of the
equivalence. -/
def smallEtaleModelPushforwardIso :
    (smallEtaleModelRingedToposHom B S hS X).pushforwardModules ≅
      ((modulesEquivModelModules B S hS X.1 X.2).inverse :
        SheafOfModules.{u}
            (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O) ⥤
          SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  (smallEtaleModelRingedSiteHom B S hS X).pushforwardToposIsoGeneral ≪≫ Iso.refl _

/-- The pullback of modules from the small étale site to the model is the functor of the
equivalence. -/
def smallEtaleModelPullbackIso :
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := (smallEtaleModelRingedSite B S hS X.1 X.2).toRingedTopos)
        (Y := smallEtaleRingedTopos B S hS X)
        (smallEtaleModelRingedToposHom B S hS X).toModulesHom ≅
      (smallEtaleModelModulesEquivalence B S hS X).functor :=
  Adjunction.leftAdjointUniq
    ((RingedToposHom.pullbackAdjPushforwardModules
      (smallEtaleModelRingedToposHom B S hS X)).ofNatIsoRight
        (smallEtaleModelPushforwardIso B S hS X))
    (smallEtaleModelModulesEquivalence B S hS X).toAdjunction

open DCAG.Cohomology.DerivedPullbackOfToposHom in
/-- The pullback of modules from the small étale site to the model has a left derived functor. -/
instance hasLeftDerivedFunctor_smallEtaleModelPullbackOnHomotopy :
    (pullbackOnHomotopy (smallEtaleModelRingedToposHom B S hS X)).HasLeftDerivedFunctor
    (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS X)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy
    (X := (smallEtaleModelRingedSite B S hS X.1 X.2).toRingedTopos)
    (Y := smallEtaleRingedTopos B S hS X) (smallEtaleModelRingedToposHom B S hS X)

open DCAG.Cohomology.DerivedPullbackOfToposHom in
/-- The derived pullback from the small étale site to the model is the derived equivalence. -/
def smallEtaleModelDerivedPullbackIso :
    derivedPullback (X := (smallEtaleModelRingedSite B S hS X.1 X.2).toRingedTopos)
        (Y := smallEtaleRingedTopos B S hS X) (smallEtaleModelRingedToposHom B S hS X) ≅
      (smallEtaleModelDerivedEquivalence B S hS X).functor :=
  haveI := RingedToposHom.pullbackModules_additive (smallEtaleModelRingedToposHom B S hS X)
  DCAG.Homology.leftDerivedIsoMapDerivedCategoryOfIso _ _ _
    (derivedPullbackComparison (smallEtaleModelRingedToposHom B S hS X))
    (smallEtaleModelPullbackIso B S hS X)

/-- Two complexes of modules on the model have a total tensor complex. -/
theorem hasMapBifunctor_sheafTensor_smallEtaleModel
    (K₁ K₂ : CochainComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O)) ℤ) :
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (smallEtaleModelRingedSite B S hS X.1 X.2).O) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor.{u, u, u, u, u} _ K₁ K₂

attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel

open DCAG.Cohomology.DerivedPullbackOfToposHom in
/-- The derived equivalence with the model takes `K ⊗^L L` to the derived tensor product of the
images, naturally in `K` and `L`. -/
def smallEtaleModelDerivedTensorIso :
    Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X) ⋙
        (smallEtaleModelDerivedEquivalence B S hS X).functor ≅
      (smallEtaleModelDerivedEquivalence B S hS X).functor.prod
          (smallEtaleModelDerivedEquivalence B S hS X).functor ⋙
        Functor.uncurry.obj (DCAG.SheafOfModules.derivedTensorProductFunctor
          (smallEtaleModelRingedSite B S hS X.1 X.2)) :=
  Functor.isoWhiskerLeft _ (smallEtaleModelDerivedPullbackIso B S hS X).symm ≪≫
    derivedPullbackTensorIso (smallEtaleModelRingedToposHom B S hS X)
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct.{u, u} _)
      (smallEtaleDerivedTensorProduct B S hS X) ≪≫
    Functor.isoWhiskerRight (NatIso.prod (smallEtaleModelDerivedPullbackIso B S hS X)
      (smallEtaleModelDerivedPullbackIso B S hS X)) _

/-- The derived equivalence with the model takes perfect objects to perfect objects. -/
theorem isPerfect_smallEtaleModelDerivedEquivalence_functor_obj
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    RingedSite.IsPerfect (smallEtaleModelRingedSite B S hS X.1 X.2)
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E) :=
  RingedSite.isPerfect_mapDerivedCategory_pushforwardEquivalenceOfIsIso
    (X := smallEtaleModelRingedSite B S hS X.1 X.2) (Y := smallEtaleRingedSite B S hS X.1 X.2)
    (smallEtaleModelEquivalence B S hS X.1)
    (hfun := smallEtaleModelRingedSite_functor_isContinuous B S hS X.1 X.2)
    (hinv := smallEtaleModelRingedSite_inverse_isContinuous B S hS X.1 X.2)
    (𝟙 _) (hρ := IsIso.id _) E hE

/-- The map of structure sheaves over the counit of the equivalence of sites is an isomorphism. -/
instance isIso_reindexBackSharp_smallEtaleModel :
    IsIso (DCAG.SheafOfModules.reindexBackSharp (J' := smallEtaleModelTopology B S hS X.1)
      (smallEtaleModelEquivalence B S hS X.1) (ringedToposStructureRingSheaf B S hS X)) := by
  have : IsIso ((sheafToPresheaf _ _).map (DCAG.SheafOfModules.reindexBackSharp
      (J' := smallEtaleModelTopology B S hS X.1) (smallEtaleModelEquivalence B S hS X.1)
      (ringedToposStructureRingSheaf B S hS X))) :=
    inferInstanceAs (IsIso (Functor.whiskerRight
      (NatTrans.op (smallEtaleModelEquivalence B S hS X.1).counit) _))
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

/-- The inverse of the derived equivalence with the model takes perfect objects to perfect objects.
-/
theorem isPerfect_smallEtaleModelDerivedEquivalence_inverse_obj
    (N : DerivedCategory (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O)))
    (hN : RingedSite.IsPerfect (smallEtaleModelRingedSite B S hS X.1 X.2) N) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2)
      ((smallEtaleModelDerivedEquivalence B S hS X).inverse.obj N) :=
  RingedSite.isPerfect_mapDerivedCategory_pushforwardEquivalenceOfIsIso
    (X := smallEtaleRingedSite B S hS X.1 X.2) (Y := smallEtaleModelRingedSite B S hS X.1 X.2)
    (smallEtaleModelEquivalence B S hS X.1).symm
    (hfun := smallEtaleModelRingedSite_inverse_isContinuous B S hS X.1 X.2)
    (hinv := smallEtaleModelRingedSite_functor_isContinuous B S hS X.1 X.2)
    (DCAG.SheafOfModules.reindexBackSharp (J' := smallEtaleModelTopology B S hS X.1)
      (smallEtaleModelEquivalence B S hS X.1) (ringedToposStructureRingSheaf B S hS X))
    (hρ := isIso_reindexBackSharp_smallEtaleModel B S hS X) N hN

end AlgebraicGeometry.Space
