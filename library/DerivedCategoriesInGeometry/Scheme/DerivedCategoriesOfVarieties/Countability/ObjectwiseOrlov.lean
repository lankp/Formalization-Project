/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Countability/ObjectwiseOrlov.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.Divisors.Relative.SmoothSection
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IntegralTransformQcoh.Convolution
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.TestModuleStalk
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularImmersion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonAffine
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectPerfectObjectsCanonical
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.KernelCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DerivedTensorSymmetry
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SiblingFunctors.InclusionTriangulated
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDerivedModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoherentModuleDegreeZero
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import Preliminaries.CohomologyOfSheaves.MoreMorphisms.PseudoCoherentThree.DerivedChowFourierMukai
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundle.Flat
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.NoDeformations.DerivedStalkHomology
public import SchemeTheory.PropertiesOfSchemes.InvertiblePushforwardSection
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Linear
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.KFlatTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.SingleKernel
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeAtLocally
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme

/-!
# The derived pullback along a section

## Main definitions

* `AlgebraicGeometry.derivedPullbackCompIsoIdOfCompEqId`: `L r^* ⋙ L p^* ≅ 𝟭` when `p ≫ r = 𝟙`.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Changing the kernel along an automorphism of the first factor -/

section Automorphism

variable {U V W : Scheme.{u}}

/-- `L r^* ⋙ L p^* ≅ 𝟭` when `p ≫ r = 𝟙`, by `L(p ≫ r)^* ≅ L r^* ⋙ L p^*` ([Stacks, Tag 0D5S]) and
`L(𝟙)^* ≅ 𝟭`. -/
def derivedPullbackCompIsoIdOfCompEqId (p : U ⟶ V) (r : V ⟶ U) (h : p ≫ r = 𝟙 U) :
    derivedPullback r ⋙ derivedPullback p ≅ 𝟭 (DerivedCategory U.Modules) :=
  DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical
      p.toLRSHom.toShHom r.toLRSHom.toShHom ≪≫
    eqToIso (by rw [← shHom_comp, h]; rfl) ≪≫
    DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackIdIso U.toRingedSpace

end Automorphism

end AlgebraicGeometry
