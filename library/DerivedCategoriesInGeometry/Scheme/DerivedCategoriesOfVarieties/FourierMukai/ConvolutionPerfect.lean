/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/ConvolutionPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeUnitSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedVarieties.FourierMukai.ProjectionFormulaDischarged
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.GenericFlatness.FlatSingleDerivedPullback
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentThree.TorIndependenceBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.BoundedFlatRepresentative
public import Preliminaries.CohomologyOfSheaves.RelativeTorIndependentBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.MayerVietorisTorDimension
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Flat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct

/-!
# Perfectness of the convolution kernel over a Noetherian base

Let `f : X ⟶ S`, `g : Y ⟶ S`, `h : Z ⟶ S`. If `X ×_S Z` is Noetherian and the middle morphism
`g` is flat, proper and of finite presentation, then the convolution
`R pr_{13,*}(L pr_{12}^*K ⊗^𝐋 L pr_{23}^*M)` of [Stacks, Tag 0FYS] of a perfect `K` on
`X ×_S Y` and a perfect `M` on `Y ×_S Z` is perfect on `X ×_S Z`: `pr_{13}` is a base change of
`g`, hence a perfect proper morphism, and [Stacks, Tag 0B6G] applies.

## Implementation notes

This is the Noetherian case of the perfectness clause (3) of the category of
[Stacks, Tag 0G0F], whose source reference is [Stacks, Tag 0B91]. The general case is not proved
here and no `@[stacks 0G0F]` attribute is attached.

## References

* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
* [Stacks Project, Tag 0G0F](https://stacks.math.columbia.edu/tag/0G0F)
* [Stacks Project, Tag 0B6G](https://stacks.math.columbia.edu/tag/0B6G)
* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 09UA](https://stacks.math.columbia.edu/tag/09UA)
* [Stacks Project, Tag 09J5](https://stacks.math.columbia.edu/tag/09J5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.PerfectComplexes (IsPerfect)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

section Perfect

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- The derived tensor product of two perfect complexes on a scheme is perfect, [Stacks, Tag 09J5],
in the spelling `AlgebraicGeometry.dtenR` that the convolution kernel is built with. -/
theorem isPerfect_dtenR {W : Scheme.{u}} (A B : DerivedCategory W.Modules)
    (hA : IsPerfect (X := W.toRingedSpace) A) (hB : IsPerfect (X := W.toRingedSpace) B) :
    IsPerfect (X := W.toRingedSpace) ((dtenR W B).obj A) :=
  RingedSpace.isPerfect_canonicalDerivedTensorProduct _ A B hA hB

/-- **[Stacks, Tag 0B6G]** in the spelling `AlgebraicGeometry.dpush` of the derived direct image
that the convolution kernel is built with: for `p : V ⟶ W` flat, of finite presentation (hence
perfect) and proper, with `W` Noetherian, the derived direct image of a perfect complex is
perfect. -/
theorem isPerfect_dpush_of_perfect_of_isProper {V W : Scheme.{u}} (p : V ⟶ W) [IsNoetherian W]
    [Flat p] [LocallyOfFinitePresentation p] [IsProper p] (E : DerivedCategory V.Modules)
    (hE : IsPerfect (X := V.toRingedSpace) E) :
    IsPerfect (X := W.toRingedSpace) ((dpush p).obj E) :=
  DCAG.AlgebraicGeometry.PerfectProperDirectImage.isPerfect_derivedPushforward_of_isPerfect p E hE

end Perfect

end AlgebraicGeometry

end
