/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdentityKernelBoxVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularCoherentPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.BoxDisplay
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Preliminaries.CohomologyOfSheaves.Cech.ComplexComparison
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaQCohCoproducts
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaTriangles
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.DerivedCategories.TopDegreeBaseChange.TopSingleProjection
public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.ExternalTensorResolution
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.LimitsOfSchemes.TopDegreePullbackIdentity
public import SchemeTheory.LimitsOfSchemes.TopDegreeTensorNaturality
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentThree.TorIndependenceBaseChange
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension
public import SchemeTheory.Schemes.Cohomology.Cech.StandardCoverCofinality
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# Morphisms from the structure sheaf and direct images

For a morphism `p : V ⟶ W` of schemes and `B` in `D(𝒪_V)` one has
`Hom(𝒪_V, B[i]) = Hom(𝒪_W, Rp_* B[i])`.

## Main definitions

* `homSingleUnitPushforwardEquiv`: this bijection.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 079W, 0D5W
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

attribute [local instance 100000] HasDerivedCategory.standard

/-- The bijection `Hom(𝒪_V, B[i]) ≃ Hom(𝒪_W, (Rp_* B)[i])`, for a morphism `p : V ⟶ W` and `B` in
`D(𝒪_V)`. -/
def homSingleUnitPushforwardEquiv {V W : Scheme.{u}} (p : V ⟶ W)
    (B : DerivedCategory V.Modules) (i : ℤ) :
    ((DerivedCategory.singleFunctor V.Modules 0).obj
          (SheafOfModules.unit V.ringCatSheaf) ⟶ B⟦i⟧) ≃
      ((DerivedCategory.singleFunctor W.Modules 0).obj (SheafOfModules.unit W.ringCatSheaf) ⟶
        ((Scheme.Modules.derivedPushforward p).obj B)⟦i⟧) :=
  letI := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCommShift
    p.toLRSHom.toShHom
  (Iso.homCongr (derivedPullbackStructureSheafIso p) (Iso.refl (B⟦i⟧))).symm.trans
    (((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
          p.toLRSHom.toShHom).homEquiv _ _).trans
      (Iso.homToEquiv
        (((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
          p.toLRSHom.toShHom).commShiftIso i).app B)))

end DCAG.Duality
