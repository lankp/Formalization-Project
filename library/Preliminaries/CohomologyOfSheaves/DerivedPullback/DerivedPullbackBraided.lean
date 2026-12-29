/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/DerivedPullbackBraided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorBraided
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatMonoidalFunctorBraided
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexBraided
public import Preliminaries.Categories.Monoidal.ReseatFunctor
public import Preliminaries.Categories.Monoidal.ReseatFunctorBraided
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackMonoidal
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackKFlatMonoidal

/-!
# Derived pullback is a braided monoidal functor

For a morphism of ringed spaces `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)`, the strong monoidal structure of
`Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` of [Stacks, Tag 079U] is compatible with the symmetries of the derived
tensor products: `Lf^*` is a braided monoidal functor, at any models of the two derived
categories, for `derivedMonoidal`/`derivedSymmetric` and for the re-seated
`canonicalDerivedMonoidal`/`canonicalDerivedSymmetric`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.pullbackBraided` — `f^*` is braided.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackBraided` — `Lf^*` is braided for
  `derivedMonoidal`/`derivedSymmetric`.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalBraided` — `Lf^*` is braided for
  `canonicalDerivedMonoidal`/`canonicalDerivedSymmetric`.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal_δ_braiding`: the
  oplax tensorator of `derivedPullbackCanonicalMonoidal` commutes with the symmetries,
  `Lf^*(β_{K,M}) ≫ δ(M, K) = δ(K, M) ≫ β_{Lf^*K, Lf^*M}`.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open CochainComplex.KFlatBifunctor RingedSpaceModuleAdjunction

universe w₁ w₂ u

namespace DCAG.Cohomology.DerivedPullbackTensor

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules
  monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory
  abelianStructureSheafRing

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The braiding axiom of `f^*` in oplax form, at the spelling of the strict structure. -/
private theorem pullback_braiding_aux
    (A B : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)) :
    (DCAG.RingedSpace.pullbackFunctor f).map
        (@BraidedCategory.braiding _ _ (DCAG.PullbackGradedAlgebra.monoidalCategory Y)
          (DCAG.PullbackTensorCoherence.braidedCategory Y) A B).hom ≫
      DCAG.PullbackTensorCoherence.pullbackTensorComparison f B A =
    DCAG.PullbackTensorCoherence.pullbackTensorComparison f A B ≫
      (@BraidedCategory.braiding _ _ (DCAG.PullbackGradedAlgebra.monoidalCategory X)
          (DCAG.PullbackTensorCoherence.braidedCategory X)
          ((DCAG.RingedSpace.pullbackFunctor f).obj A)
          ((DCAG.RingedSpace.pullbackFunctor f).obj B)).hom :=
  DCAG.PullbackTensorCoherence.pullbackTensorComparison_braiding f A B

/-- **`f^*` on sheaves of modules is a braided monoidal functor**, for the re-seated symmetric
structures and the monoidal structure whose oplax tensorator is the comparison of
[Stacks, Tag 01CD]. -/
@[instance_reducible]
def pullbackBraided : (DCAG.KFlat.modulePullback f).Braided :=
  Functor.Braided.ofOplax _ fun A B ↦ by
    rw [DCAG.PullbackSheafTensor.braiding_eq_strict,
      DCAG.PullbackSheafTensor.braiding_eq_strict]
    exact pullback_braiding_aux f A B

section Model

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]

attribute [local instance] hasDerivedCategoryModulesX hasDerivedCategoryModulesY

/-- **Derived pullback is a braided monoidal functor** `D(𝒪_Y) ⥤ D(𝒪_X)`, for
`DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` and
`DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric` on both sides, extending
`derivedPullbackKFlatMonoidal`. -/
@[instance_reducible]
def derivedPullbackBraided :
    @Functor.Braided _ _ (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Y.sheaf)
      (DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric Y.sheaf).toBraidedCategory _ _
      (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf)
      (DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric X.sheaf).toBraidedCategory
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) :=
  letI := pullbackBraided f
  CochainComplex.KFlatMonoidal.derivedFunctorBraided (DCAG.KFlat.modulePullback f)
    (Functor.mapHomologicalComplexTensorator_braiding (DCAG.KFlat.modulePullback f))
    (kFlat_pullbackComplex f)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution X.sheaf)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (derivedPullbackKFlatIso f)

/-- **Derived pullback is a braided monoidal functor** `D(𝒪_Y) ⥤ D(𝒪_X)` for the re-seated
structures `DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal` and
`DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric`, whose tensor product is the
derived tensor product of [Stacks, Tag 06YU] on the nose, extending
`derivedPullbackCanonicalMonoidal`. -/
@[instance_reducible]
def derivedPullbackCanonicalBraided :
    @Functor.Braided _ _ (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf)
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric Y.sheaf).toBraidedCategory
      _ _ (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric X.sheaf).toBraidedCategory
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) :=
  @MonoidalCategory.reseatFunctorBraided _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric Y.sheaf).toBraidedCategory _ _ _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric X.sheaf).toBraidedCategory _ _
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (derivedPullbackBraided f)
    (DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso X.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.sheaf)

/-- **The oplax tensorator of `Lf^*` commutes with the symmetries** ([Stacks, Tag 079U]): for
`K`, `M` in `D(𝒪_Y)`, `Lf^*(β_{K,M}) ≫ δ(M, K) = δ(K, M) ≫ β_{Lf^*K, Lf^*M}`, for the monoidal
structure `derivedPullbackCanonicalMonoidal` and the symmetries `canonicalDerivedSymmetric`. -/
theorem derivedPullbackCanonicalMonoidal_δ_braiding
    (K M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
        (@BraidedCategory.braiding _ _
          (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf)
          (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric
            Y.sheaf).toBraidedCategory K M).hom ≫
      @Functor.OplaxMonoidal.δ _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf) _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
        (derivedPullbackCanonicalMonoidal f).toOplaxMonoidal M K =
    @Functor.OplaxMonoidal.δ _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf) _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
        (derivedPullbackCanonicalMonoidal f).toOplaxMonoidal K M ≫
      (@BraidedCategory.braiding _ _
          (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
          (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric
            X.sheaf).toBraidedCategory
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj K)
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj M)).hom :=
  @Functor.map_braiding_comp_δ _ _
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric Y.sheaf).toBraidedCategory
    _ _ (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric X.sheaf).toBraidedCategory
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (derivedPullbackCanonicalBraided f) K M

end Model

end DCAG.Cohomology.DerivedPullbackTensor

end
