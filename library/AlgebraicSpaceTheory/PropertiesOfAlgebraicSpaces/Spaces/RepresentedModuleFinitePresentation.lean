/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedModuleFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatLocusGeometricPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherentSelfChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesId
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.AffinePullbackCentral
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite
public import SchemeTheory.TopologiesOnSchemes.SiteEquivalenceFinitePresentation
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Finite presentation of the module associated to a module on a scheme

Let $M$ be a quasi-coherent module on a scheme $U$. It is of finite presentation if and only if the
associated module on the algebraic space $h_U$ is.

## Main results

* `AlgebraicGeometry.Space.isFinitePresentationOnSite_representedModuleFunctor_obj`: the associated
  module of a module of finite presentation is of finite presentation. The converse stands after it.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (X : Scheme.{u}) (hX : B.Contains X)

/-- Abelian presheaves on the slices of the small étale site of a scheme have associated sheaves. -/
instance hasWeakSheafify_over_ringedTopos (V : (ringedTopos B X hX).C) :
    HasWeakSheafify ((ringedTopos B X hX).J.over V) AddCommGrpCat.{u} := by
  let V' : SmallEtale B X hX := V
  have : EssentiallySmall.{u} (Over V') :=
    inferInstanceAs (EssentiallySmall.{u} (CostructuredArrow (𝟭 (SmallEtale B X hX)) V'))
  have : HasSheafify ((topology B X hX).over V') AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{u} _ _
  exact inferInstanceAs (HasWeakSheafify ((topology B X hX).over V') AddCommGrpCat.{u})

/-- The local isomorphisms of abelian presheaves on the slices of the small étale site of a scheme
are the locally bijective morphisms. -/
instance wEqualsLocallyBijective_over_ringedTopos (V : (ringedTopos B X hX).C) :
    ((ringedTopos B X hX).J.over V).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  let V' : SmallEtale B X hX := V
  have : EssentiallySmall.{u} (Over V') :=
    inferInstanceAs (EssentiallySmall.{u} (CostructuredArrow (𝟭 (SmallEtale B X hX)) V'))
  exact inferInstanceAs (((topology B X hX).over V').WEqualsLocallyBijective AddCommGrpCat.{u})

/-- For a module of finite presentation on a scheme, the associated module on the small étale site
is of finite presentation. -/
theorem isFinitePresentation_associatedModule_obj (M : X.Modules) [hM : M.IsFinitePresentation] :
    ((associatedModule B X hX).obj M).IsFinitePresentation :=
  have : SheafOfModules.IsFinitePresentation
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.zariskiRingedTopos.O)) M := hM
  DCAG.SheafOfModules.Intrinsic.isFinitePresentation_of_iso ((assocIso B X hX).app M)
    (DCAG.Sheaves.FinitePresentation.isFinitePresentation_pullbackModules
      (toZariskiAbstractRingedToposHom B X hX).toRingedToposModulesHom M)

end AlgebraicGeometry.SmallEtale

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The equivalence of the modules on the small étale sites of $U$ and of $h_U$ preserves finite
presentation. -/
theorem isFinitePresentation_representedSmallEtaleModuleEquivalence_functor_obj
    (N : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U))
    (hN : N.IsFinitePresentation) :
    ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj N).IsFinitePresentation :=
  DCAG.SheafOfModules.isFinitePresentation_reindexEquivalence_functor_obj
    (SmallEtale.topology B S hS (yoneda.obj U))
    (representedSmallEtaleEquivalence B S hS U)
    (J := representedSchemeSmallEtaleTopology B S hS U)
    (_root_.AlgebraicGeometry.SmallEtale.ringedTopos (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).O N hN

/-- For a quasi-coherent module of finite presentation on a scheme $U$, the associated module on
$h_U$ is of finite presentation ([Stacks, Tag 03DL] (7)). -/
theorem isFinitePresentationOnSite_representedModuleFunctor_obj
    (M : (SheafOfModules.isQuasicoherent
      ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory)
    [M.obj.IsFinitePresentation] :
    ((representedModuleFunctor B S hS U).obj M).IsFinitePresentationOnSite := by
  have h := isFinitePresentation_representedSmallEtaleModuleEquivalence_functor_obj B S hS U _
    (_root_.AlgebraicGeometry.SmallEtale.isFinitePresentation_associatedModule_obj
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property M.obj)
  exact SheafOfModules.isFinitePresentationOnSite_of_isFinitePresentation
    (S := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS (schemeSpace U)).O)
    ((representedModuleFunctor B S hS U).obj M) (h := h)

/-- A quasi-coherent module on a scheme $U$ is of finite presentation if the associated module on
$h_U$ is. -/
theorem isFinitePresentation_of_isFinitePresentationOnSite_representedModuleFunctor_obj
    (M : (SheafOfModules.isQuasicoherent
      ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory)
    (h : ((representedModuleFunctor B S hS U).obj M).IsFinitePresentationOnSite) :
    M.obj.IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation _).prop_of_iso
    (representedZariskiRestrictionRepresentedQuasicoherentIso B S hS U M.obj M.property)
    (isFinitePresentation_restrictToChart B S hS (schemeSpace U)
      ((representedModuleFunctor B S hS U).obj M)
      ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj M).property h
      (selfChart B S hS U))

end AlgebraicGeometry.Space
