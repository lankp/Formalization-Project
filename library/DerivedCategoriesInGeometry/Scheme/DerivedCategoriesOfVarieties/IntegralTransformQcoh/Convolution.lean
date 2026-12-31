/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/IntegralTransformQcoh/Convolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.AffinePushforwardExact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import Preliminaries.HomologicalAlgebra.DerivedCoherent.SerreClass
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.SheavesOfModules.Flat.PullbackTensorExact
public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebraObj
public import Preliminaries.Stacks.Sites.Descent.OfRefinement
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.CohomologyOfSchemes.DerivedVarieties.ExternalTensor.Basic
public import SchemeTheory.CohomologyOfSchemes.RelativeCechAcyclic.Basic
public import SchemeTheory.ConstructionsOfSchemes.Descent
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.PullbackCover
public import SchemeTheory.Descent.ModuleGlueChartAdjunct
public import SchemeTheory.Descent.ModuleGlueOverlapCocycle
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Equivalence
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformFlatnessTransport
public import SchemeTheory.PropertiesOfSchemes.AffineExtend.Induction
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.Varieties.ClosedCoverGlue.Sections

/-!
# Convolution of kernels and composition of integral transforms

Let `R` be a commutative ring and let `X`, `Y` and `Z` be schemes over `R`.  A quasi-coherent
kernel `K` on `X ×_R Y` has the integral transform
`F_K : F ↦ pr_{2,*}(pr_1^*F ⊗_{𝒪_{X ×_R Y}} K)` of Tag 0FZB, and likewise a quasi-coherent
kernel `L` on `Y ×_R Z` has `F_L`.  This file builds the convolution
`K * L = pr_{13,*}(pr_{12}^*K ⊗_{𝒪_{X ×_R Y ×_R Z}} pr_{23}^*L)` on `X ×_R Z` and identifies
`F_L ∘ F_K` with `F_{K * L}`.

## Main definitions

* `AlgebraicGeometry.convolutionKernel` is its direct image `K * L` along `pr_{13}`, as a
  quasi-coherent module on `X ×_R Z`.
* `AlgebraicGeometry.convolutionTripleIso` computes `F_L ∘ F_K`, for `F_L` left exact, as the
  direct image to `Z` of `pr_1^*(−) ⊗ pr_{12}^*K ⊗ pr_{23}^*L` on the triple fibre product.

## Main results

* `AlgebraicGeometry.isPullback_fourierMukaiPr12_pr13`: the square with sides `pr_{12}`, `pr_{13}`
  over the two projections to `X` is cartesian, so `pr_{13}` is a base change of
  `pr_1 : X ×_R Y ⟶ X` and hence of `Y ⟶ Spec R`.  This is what makes the convolution
  quasi-coherent under the source's hypotheses on `Y` alone.

## Implementation notes

The triple fibre product and its three projections are
`AlgebraicGeometry.fourierMukaiTripleProduct` and `AlgebraicGeometry.fourierMukaiPr12`,
`AlgebraicGeometry.fourierMukaiPr23`, `AlgebraicGeometry.fourierMukaiPr13` of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition`, where
they are built
for the derived composition of Tag 0FYS; they are reused here rather than built a second time,
and the cartesian square `AlgebraicGeometry.isPullback_fourierMukaiPr12_pr23` the base-change
step needs is proved there.

The comparison is an isomorphism of functors between categories of quasi-coherent modules, so
naturality in the input module is part of the datum.  It is obtained by lifting an isomorphism
of the pullback--tensor--pushforward formulae of Tag 0FZB through the fully faithful inclusion
of the quasi-coherent modules of the target, using the comparison isomorphism of
`AlgebraicGeometry.IntegralTransformData`, exactly as the change-of-space isomorphisms of
Tag 0FZF are.

The chain of comparisons is the one of the derived statement Tag 0FYS: base change along the
cartesian square relating `pr_{12}` and `pr_{23}`, the projection formula at `pr_{23}` and the
projection formula at `pr_{13}`.  None of the three morphisms is affine in the generality of the
tag, and none of the three comparisons is invertible on all quasi-coherent modules.  The source's
proof instead computes sections over `U ×_R W` for affine opens `U ⊆ X`, `W ⊆ Z`, where the
morphisms become affine (Tags 02KG and 0FZE).  This file follows the same localisation in
`StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.ConvolutionComparison`:
the composite of the first two comparisons is invertible because both of its sides carry the
Čech diagram of an affine cover of `X` to a limit, the second side by left exactness of `F_L`,
and the projection formula at `pr_{13}` is invertible at `p^*M` because it is so over each
`p^{-1}(U)`, where `M|_U` has a presentation by free modules and the right exactness of `F_L`
supplies the cokernel step.

## References

* [Stacks Project, Tag 0GPC](https://stacks.math.columbia.edu/tag/0GPC)
* [Stacks Project, Tag 0FZH](https://stacks.math.columbia.edu/tag/0FZH)
* [Stacks Project, Tag 0FZB](https://stacks.math.columbia.edu/tag/0FZB)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry

/-! ### The third cartesian square of the triple fibre product -/

section Geometry

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- **The triple fibre product is the fibre product of `X ×_S Y` and `X ×_S Z` over `X`**: the
square with sides `pr_{12}`, `pr_{13}` over the two projections to `X` is cartesian.

Together with `AlgebraicGeometry.isPullback_fourierMukaiPr12_pr23` this is the third of the three
cartesian squares the triple fibre product carries.  It exhibits `pr_{13}` as a base change of
`pr_1 : X ×_S Y ⟶ X`, which is itself a base change of `g`, and that is how the properties of
`pr_{13}` are deduced from those of `g` alone below. -/
theorem isPullback_fourierMukaiPr12_pr13 :
    IsPullback (fourierMukaiPr12 f g h) (fourierMukaiPr13 f g h) (pullback.fst f g)
      (pullback.fst f h) := by
  refine (IsPullback.of_right ?_ (fourierMukaiPr13_fst f g h)
    (IsPullback.of_hasPullback f h).flip).flip
  rw [fourierMukaiPr13_snd, pullback.condition]
  exact (IsPullback.of_hasPullback (pullback.snd f g ≫ g) h).flip

/-- The first projection of `X ×_S Y` is a base change of `g`, hence quasi-compact when `g`
is. -/
instance quasiCompact_pullbackFst_of_quasiCompact_right [QuasiCompact g] :
    QuasiCompact (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f g).flip inferInstance

/-- The first projection of `X ×_S Y` is a base change of `g`, hence quasi-separated when `g`
is. -/
instance quasiSeparated_pullbackFst_of_quasiSeparated_right [QuasiSeparated g] :
    QuasiSeparated (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f g).flip inferInstance

/-- `pr_{13}` is quasi-compact as soon as the middle morphism `g` is, being a base change of a
base change of `g`.  This is sharper than deducing it from all three morphisms. -/
instance quasiCompact_fourierMukaiPr13_of_quasiCompact_middle [QuasiCompact g] :
    QuasiCompact (fourierMukaiPr13 f g h) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_fourierMukaiPr12_pr13 f g h) inferInstance

/-- `pr_{13}` is quasi-separated as soon as the middle morphism `g` is, being a base change of a
base change of `g`. -/
instance quasiSeparated_fourierMukaiPr13_of_quasiSeparated_middle [QuasiSeparated g] :
    QuasiSeparated (fourierMukaiPr13 f g h) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_fourierMukaiPr12_pr13 f g h) inferInstance

/-- `pr_{13}` is affine as soon as the middle morphism `g` is, being a base change of a base
change of `g`. -/
instance isAffineHom_fourierMukaiPr13_of_isAffineHom_middle [IsAffineHom g] :
    IsAffineHom (fourierMukaiPr13 f g h) :=
  have : IsAffineHom (pullback.fst f g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f g).flip inferInstance
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_fourierMukaiPr12_pr13 f g h) this

/-- The second projection of `X ×_S Y` is a base change of `f`, hence affine when `f` is. -/
instance isAffineHom_pullbackSnd_of_isAffineHom_left [IsAffineHom f] :
    IsAffineHom (pullback.snd f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f g) inferInstance

/-- `pr_{23}` is affine as soon as the outer morphism `f` is, being a base change of the second
projection of `X ×_S Y` and hence of `f`. -/
instance isAffineHom_fourierMukaiPr23_of_isAffineHom_outer [IsAffineHom f] :
    IsAffineHom (fourierMukaiPr23 f g h) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_fourierMukaiPr12_pr23 f g h) inferInstance

end Geometry

end AlgebraicGeometry

end
