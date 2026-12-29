/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/OpenImmersionSingleIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated

/-!
# The derived pullback along an open immersion on classes of complexes and on single complexes

Pullback of sheaves of modules along an open immersion of ringed spaces is exact, so its left
derived functor is the functor it induces on derived categories
(`DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenImmersionIso`). This file reads that
identification on the class of a complex and on a module placed in a single degree, shifted or
not.

## Main results

* `DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenImmersionComplexIso`:
  `Li^*(Q A) ≅ Q(i^*A)`.
* `DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenImmersionSingleIso`:
  `Li^*(A[j]) ≅ (i^*A)[j]`, with no flatness asked of `A`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.HigherDirectImage

namespace DCAG.Cohomology.DerivedOpenImmersion

universe u

attribute [local instance] HasDerivedCategory.standard

section OpenImmersion

variable {X Y : RingedSpace.{u, u}} (i : X ⟶ Y) [SheafedSpace.IsOpenImmersion i]

/-- **`Li^*(Q A) ≅ Q(i^*A)`**: the derived pullback along an open immersion of ringed spaces of
the class of a cochain complex is the class of its degreewise pullback.

`derivedPullbackOpenImmersionIso` says the derived pullback is the functor the degreewise pullback
induces on derived categories, and `CategoryTheory.Functor.mapDerivedCategoryFactors` says that
functor takes the class of a complex to the class of the degreewise image.

`DCAG.Cohomology.ProjectionFormulaPerfect.derivedPullbackRestrictComplexIso` is the same
statement for the particular open immersion `X.ofRestrict U.isOpenEmbedding`, written with
`AlgebraicGeometry.RingedSpace.restrictComplex`; this is the form for an arbitrary open immersion,
which is what a base change taken as a genuine fibre product produces. -/
def derivedPullbackOpenImmersionComplexIso
    (A : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :
    (derivedPullback i).obj (DerivedCategory.Q.obj A) ≅
      DerivedCategory.Q.obj
        (((modulePullback i).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) :=
  (derivedPullbackOpenImmersionIso i).app _ ≪≫
    (modulePullback i).mapDerivedCategoryFactors.app A

/-- **`Li^*(A[j]) ≅ (i^*A)[j]`**: the derived pullback along an open immersion of ringed spaces of
a module placed in the degree `j` is its degreewise pullback placed in the degree `j`.

No flatness is asked of `A`, and the degree is arbitrary: pullback along an open immersion is
exact, so `derivedPullbackOpenImmersionComplexIso` presents the derived pullback of the single
complex as the class of its degreewise pullback, and
`HomologicalComplex.singleMapHomologicalComplex` identifies that with the single complex of the
pullback.

`DCAG.Cohomology.FlatSingleDerivedPullback.derivedPullbackSingleIso` and
`derivedPullbackSingleIsoOfFlat` of
`Scheme/DerivedCategoriesOfSchemes/PullbackPushforwardTensor.lean` are the
same statement for an arbitrary morphism of ringed spaces, respectively of schemes, at the cost
of flatness of `A` and only in degree zero: there the route is the K-flatness of `A[0]`, which
is what flatness buys, whereas here the exactness of `i^*` does the work and the module is
unconstrained. -/
def derivedPullbackOpenImmersionSingleIso (j : ℤ)
    (A : SheafOfModules.{u} (structureSheafRing Y)) :
    (derivedPullback i).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) j).obj A) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) j).obj
        ((modulePullback i).obj A) :=
  (derivedPullback i).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ
        (SheafOfModules.{u} (structureSheafRing Y)) j).app A) ≪≫
    derivedPullbackOpenImmersionComplexIso i _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePullback i) (ComplexShape.up ℤ) j).app A) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ
      (SheafOfModules.{u} (structureSheafRing X)) j).app ((modulePullback i).obj A)).symm

end OpenImmersion

end DCAG.Cohomology.DerivedOpenImmersion

end
