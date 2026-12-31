/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedTwistedCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralDominantMorphism
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.NumericalIntersection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedQuasicoherentCohomologyComparison
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleTensor
public import AlgebraicSpaceTheory.ResolutionOfSurfacesRevisited.Spaces.RegularAlterationImpliedProperties
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.CohomologyOfSheaves.CompactSubset.RestrictionUnivLE
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerCongr
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.EtaleCohomology.Picard.SmallEtaleAssociatedModulePicard
public import SchemeTheory.Varieties.TwistedSheaf.EulerPolynomialProper

/-!
# Invertible modules on a represented algebraic space

## Main results

* `isInvertible_representedSmallEtaleModuleEquivalence_functor_obj_associatedModule`: the module on
  the algebraic space represented by a scheme `T` given by an invertible module on `T` is
  invertible.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry.Scheme (ringCatIsSheaf)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The module on `h_U` given by the associated module of `𝒪_T` is the structure sheaf. -/
def representedAssociatedModuleUnitIso :
    DCAG.SheafOfModules.Picard.UnitIso.{u, u, u, u + 1, u}
      (J₂ := SmallEtale.topology B S hS (yoneda.obj U))
          ((BigFppfOver.toScheme B S hS).obj U).presheaf
      (ringCatIsSheaf _)
      (structurePresheaf B S hS (yoneda.obj U))
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O).property
      (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
          (representedSmallEtaleModuleEquivalence B S hS U).functor) :=
  (representedSmallEtaleModuleEquivalence B S hS U).functor.mapIso
    (_root_.AlgebraicGeometry.SmallEtale.associatedModulePicardUnitIso (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property) ≪≫ Iso.refl _

/-- The passage from modules on `T` to modules on `h_U` commutes with tensor products (Stacks
03EL). -/
def representedAssociatedModuleTensorIso :
    DCAG.SheafOfModules.Picard.TensorIso.{u, u, u, u + 1, u}
      (J₂ := SmallEtale.topology B S hS (yoneda.obj U))
          ((BigFppfOver.toScheme B S hS).obj U).presheaf
      (ringCatIsSheaf _)
      (structurePresheaf B S hS (yoneda.obj U))
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O).property
      (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
          (representedSmallEtaleModuleEquivalence B S hS U).functor) := fun L N ↦
  (representedSmallEtaleModuleEquivalence B S hS U).functor.mapIso
    (_root_.AlgebraicGeometry.SmallEtale.associatedModuleTensorIso' (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property L N) ≪≫
    representedSmallEtaleModuleTensorIso B S hS U _ _

/-- The module on `yoneda.obj U` associated with an invertible `𝒪_T`-module is invertible. -/
theorem isInvertible_representedSmallEtaleModuleEquivalence_functor_obj_associatedModule
    (L : ((BigFppfOver.toScheme B S hS).obj U).Modules)
    (hL : DCAG.SheafOfModules.IsInvertible ((BigFppfOver.toScheme B S hS).obj U).presheaf
      (ringCatIsSheaf _) L) :
    DCAG.SheafOfModules.IsInvertible (structurePresheaf B S hS (yoneda.obj U))
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O).property
      ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj
        ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj L)) :=
  DCAG.SheafOfModules.Picard.isInvertible_map_obj _ _ _ _ _
    (representedAssociatedModuleUnitIso B S hS U) (representedAssociatedModuleTensorIso B S hS U)
    L hL

end AlgebraicGeometry.Space
