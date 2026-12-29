/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LineBundle/LaurentChartDictionary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerDegreeOne
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import SchemeTheory.Schemes.QuasiCoherentSheaves.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.CommutativeAlgebra.SymmetricPower.BaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerPresheafModel
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerPresheafModel
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeLocality.AffineCase
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsPresheafFunctorial
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.Schemes.AffinePreimageGluing
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.CommutativeAlgebra.DeRham.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.SheavesOfModules.Differentials.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import Preliminaries.ModulesOnSites.Sheaf.LaurentAlgebra
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerMultiplication
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Algebra
public import Preliminaries.SheavesOfModules.NonvanishingTrivialize.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.SymmetricAlgebraAffinePieces
public import Preliminaries.ModulesOnSites.Constructions.DirectSumQuasiCompactSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.ConstructionsOfSchemes.FPAlgebraSheaf.Locality
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Preliminaries.CommutativeAlgebra.SymmetricAlgebra.FinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Pullback
public import SchemeTheory.ConstructionsOfSchemes.DeRham.LineBundle.TotalSpace
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeDominating.Basic
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Away.Basic
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic

/-!
# The chart dictionary for the forms of the complement of the zero section

Let `f : X ⟶ S` be a morphism of schemes, `L` an invertible `𝒪_X`-module and `L^⋆ ⟶ X` the
complement of the zero section of the associated line bundle. Over an affine open `U` of `X`
the inverse image `π⁻¹U` of `U` in `L^⋆` is again affine, so the sections of the relative
differential forms of `L^⋆` over `π⁻¹U` admit a purely ring-theoretic description: they are the
exterior powers of the Kähler differentials of the ring `Γ(L^⋆, π⁻¹U)` over `Γ(S, V)`, for an
affine open `V` of `S` containing the image.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.exteriorGeneratorIsoSelf`: **`F ≅ ⋀¹ F`** for a sheaf of
  modules on a scheme, with `exteriorGeneratorIsoSelf_hom` naming its forward map as the
  degree-one generator `AlgebraicGeometry.Scheme.Modules.exteriorGenerator`. The reverse
  isomorphism is `AlgebraicGeometry.Scheme.Modules.exteriorPowerOneIsoSelf`; what this pair adds
  is the identification of the forward map with the generator, which is what a statement about
  the generator can be transported along.

## Main results

* `DCAG.LineBundle.Situation.isAffineOpen_laurentPreimage`: **the inverse image of an affine
  open of `X` in `L^⋆` is an affine open**, the projection being affine. This is the hypothesis
  every ring-level description of the forms over `π⁻¹U` is gated on.

## Implementation notes

What this file provides is the comparison of *modules of sections*, in each degree separately
and over one open at a time, together with the generation statements for `Ω_{L^⋆/S}` and for
`Ω^1_{L^⋆/S}`. What it does not provide is the wedge comparison, identifying
`SheafOfModules.GradedAlgebra.mul` with the product of exterior powers.

The degree-one generator has its target declared at the
`SheafOfModules (DCAG.RingedSpace.structureRingSheaf _)` indexing, while
`AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivOfIso` reads a morphism at `Y.Modules`. The
two types are equal by definition and still present different instance problems, so the `IsIso`
form `SheafOfModules.TensorExteriorSymmetricAlgebras.isIso_exteriorGenerator` cannot be consumed
here. What crosses is re-seating the *objects* rather than bridging the morphism:
`exteriorGeneratorIsoSelf` ascribes the bundle's
`SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorGeneratorIso` to the target
`AlgebraicGeometry.Scheme.Modules.exteriorPower F 1`, whose own declared type is `X.Modules`, and
definitional unfolding accepts the ascription. Two further pins are needed downstream:

* `AlgebraicGeometry.Scheme.Modules.sectionsLinearMap` has to be given `N := exteriorPower F 1`
  explicitly. Left to unification it takes the generator's own indexing, and the statement then
  elaborates but is not type-correct at `implicit` transparency, so no rewrite fires inside it;
* a span of differentials has to be written through `id (α := Γ(·, ·))`, for the reason the next
  paragraph records: a type ascription does not move the term, instance search reading its
  inferred type and not the ascription.

The scalar action on the sections of a module over an open is available at the `Γ(M, U)`
spelling of `AlgebraicGeometry.Scheme.Modules.presheaf`, and *not* at the `M.val.obj (op U)`
spelling in which `Situation.laurentDifferential` is declared: instance search does not cross
between them. The Leibniz rule is therefore stated with `Γ`, and proved by pushing the
derivation's own `PresheafOfModules.Derivation.d_mul` through
`AlgebraicGeometry.Scheme.Modules.sectionsLinearMap`, the degree-one generator of the exterior
algebra read as a `Γ(L^⋆, V)`-linear map on sections. Taking the generator as a bundled linear
map is what makes `map_smul` available over the ring the statement names.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT)
* [Stacks Project, Tag 0FU9](https://stacks.math.columbia.edu/tag/0FU9)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-! ### The degree-one exterior power of a module on a scheme -/

/-- **`F ≅ ⋀¹ F` for a sheaf of modules on a scheme**: the exterior algebra divides nothing out
in degree one. This is
`SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorGeneratorIso` of the bundle
`SheafOfModules.algebras` that `AlgebraicGeometry.Scheme.Modules.exteriorPower` is defined from,
with its target read at `AlgebraicGeometry.Scheme.Modules.exteriorPower F 1`, whose declared type
is `X.Modules`. The reverse isomorphism is
`AlgebraicGeometry.Scheme.Modules.exteriorPowerOneIsoSelf`; what this one carries, and what the
generation statements below consume, is `exteriorGeneratorIsoSelf_hom`. -/
def exteriorGeneratorIsoSelf {X : Scheme.{u}} (F : X.Modules) : F ≅ exteriorPower F 1 :=
  (_root_.SheafOfModules.algebras _ F).exteriorGeneratorIso

end AlgebraicGeometry.Scheme.Modules

end
