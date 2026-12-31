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
# Object-wise Orlov: a derived equivalence agrees object-wise with a Fourier-Mukai functor

Let `K` be a field and `X`, `Y` smooth proper `K`-schemes with a `K`-linear exact equivalence
`F : D_perf(𝒪_X) ≌ D_perf(𝒪_Y)`. This file reduces
`AlgebraicGeometry.ObjectwiseFourierMukaiOfEquivalence K` — the statement that `F` agrees object
by object with the Fourier-Mukai functor of a perfect kernel — to the two halves of the source's
argument ([Stacks, Tag 0G0B] and [Stacks, Tag 0G27]), each stated object-wise:

* `AlgebraicGeometry.FourierMukaiAgreesOnZeroDimensional K` (**part A**, the construction of
  [Stacks, Section 0G07]): for a `K`-linear exact fully faithful `F` there is a perfect kernel `P`
  on `X ×_K Y` with `Φ_P(𝓕) ≅ F(𝓕)` for every coherent `𝓕` with zero-dimensional support;
* `AlgebraicGeometry.TwistOfFixingZeroDimensional K` (**part B**, [Stacks, Tag 0G27] read over a
  field over which the automorphism it produces is the identity): a `K`-linear exact
  endofunctor `H` of `D_perf(𝒪_X)` with `H(𝓕) ≅ 𝓕` for every such `𝓕` is object-wise tensoring
  with an invertible object `L` of `D_perf(𝒪_X)`.

Given both, put `H = F⁻¹ ∘ Φ_P`; part B gives `H(E) ≅ E ⊗ L`, so for every perfect `E`,
`F(E) ≅ F(H(E ⊗ L⁻¹)) ≅ Φ_P(E ⊗ L⁻¹) ≅ Φ_{L pr_1^*L⁻¹ ⊗ P}(E)`, the last step being the
compatibility of the derived pullback with the derived tensor product
(`AlgebraicGeometry.fourierMukaiTwistIso`).

## References

* [Stacks Project, Tag 0G0B](https://stacks.math.columbia.edu/tag/0G0B)
* [Stacks Project, Tag 0G27](https://stacks.math.columbia.edu/tag/0G27)
* [Stacks Project, Tag 0G0Y](https://stacks.math.columbia.edu/tag/0G0Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Changing the kernel along an automorphism of the first factor -/

section Automorphism

variable {U V W : Scheme.{u}}

/-- `L r^* ⋙ L p^* ≅ 𝟭` when `p ≫ r = 𝟙`, by [Stacks, Tag 0D5S] and `L(𝟙)^* ≅ 𝟭`. -/
def dpullCompIsoIdOfCompEqId (p : U ⟶ V) (r : V ⟶ U) (h : p ≫ r = 𝟙 U) :
    dpull r ⋙ dpull p ≅ 𝟭 (DerivedCategory U.Modules) :=
  DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical
      p.toLRSHom.toShHom r.toLRSHom.toShHom ≪≫
    eqToIso (by rw [← shHom_comp, h]; rfl) ≪≫
    DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackIdIso U.toRingedSpace

end Automorphism

end AlgebraicGeometry
