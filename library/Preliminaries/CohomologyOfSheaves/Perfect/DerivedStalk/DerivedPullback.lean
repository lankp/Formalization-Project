/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/DerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackFromTheStalkCriterion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism

/-!
# The derived stalk of a derived pullback

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces, `x : X` and `K` a K-flat complex
of `𝒪_Y`-modules. This file computes the stalk at `x` of `Lf^* K` in the derived category:

`(Lf^* K)_x ≅ 𝒪_{X,x} ⊗_{𝒪_{Y,f x}} K_{f x}`,

the right-hand side being the degreewise base change of the stalk complex of `K` at `f x`, and
records that that complex is K-flat over `𝒪_{Y,f x}` — so the degreewise tensor product *is* the
derived one, with no further resolution.

The file assembles three earlier results, listed in the implementation notes.

## Main results

* `DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat`: on a K-flat complex `Lf^*` is degreewise
  pullback, read in the derived category at `DerivedCategory.Q`.

## Implementation notes

The three inputs, in the order they are used:

* `DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat` (Stacks
  06YJ, "computation on K-flat complexes") makes
  `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f` invertible at a
  K-flat complex. Passing from the homotopy-category spelling it is stated in to
  `DerivedCategory.Q` is `DerivedCategory.quotientCompQhIso` at both ends and
  `Functor.mapHomotopyCategoryFactors` in the middle; none of that is content.
* `AlgebraicGeometry.SheafOfModules.derivedStalkFunctorFactors` turns the derived stalk of a
  `DerivedCategory.Q`-image into the stalk complex.
* `DCAG.RingedSpace.stalkModulePullbackComplexIso` (Stacks 0098 at `ComplexShape.up ℤ`) is the
  computation itself.

K-flatness of the stalk complex is stated as
`AlgebraicGeometry.SheafOfModules.KFlatStalkwise Y.sheaf K`, the whole stalkwise predicate,
rather than `CochainComplex.KFlat` at the single point `f x`. That is not a choice of
convenience: `CochainComplex.KFlat` is stated for `ModuleCat R` with `R` commutative, so its
`ModuleCat` carries the `CommRing.toRing` spelling of the ring structure, while
`AlgebraicGeometry.SheafOfModules.stalkComplex` carries the `RingCat` one. The two are
definitionally equal, and the application at a named point does not elaborate: the `CommRing`
instance `DCAG.StalkTensor.commRing_stalk_ringSheaf` is registered for
`DCAG.SheafOfModules.Tensor.ringSheaf R` and is not found at the `structureSheafRing Y`
spelling this file's complexes are written with. Stating the stalkwise predicate as a whole
leaves the instance resolution where it already works.

`DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y K`,
`DCAG.SheafOfModules.IsKFlat Y.sheaf K` and
`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K` are the same predicate (see the
implementation notes of the module
`Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.ResolvingDatumUnconditional`),
so the hypothesis crosses between the two developments by a term-mode application and no transport.

The derived-stalk computation is one of the inputs of Stacks 0E23, the assertion that a base
change comparison is an isomorphism; it is itself Stacks 0098 transported to the derived category.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 0E23](https://stacks.math.columbia.edu/tag/0E23)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

noncomputable section

namespace DCAG.Cohomology

universe w₁ w₂ u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ)

/-- **A K-flat complex computes the derived pullback**, in the derived category rather than in
the homotopy category: `Lf^* K ≅ f^* K` for `K` K-flat, both sides read through
`DerivedCategory.Q`.

This is `DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat` with
the three localization comparisons applied at either end. The two models of the derived categories
are binders rather than the file's pinned `HasDerivedCategory.standard`: nothing in the argument
looks at the model. -/
def derivedPullbackIsoPullbackOfKFlat
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
    (hK : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y K) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
        (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  haveI := DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat
    f K hK
  (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).mapIso
      ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (structureSheafRing Y))).app K).symm ≪≫
    asIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ)).obj K)) ≪≫
    DerivedCategory.Qh.mapIso (((modulePullback f).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).app K) ≪≫
    (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing X))).app _

end DCAG.Cohomology

end

end
