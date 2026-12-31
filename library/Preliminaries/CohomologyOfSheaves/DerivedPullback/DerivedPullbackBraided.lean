/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/DerivedPullbackBraided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackKFlatMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorBraided
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatMonoidalFunctorBraided
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexBraided

/-!
# Derived pullback is a braided monoidal functor

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The monoidal structure of the derived
pullback `Lf^* : D(O_Y) ⥤ D(O_X)` is compatible with the symmetries of the derived tensor products.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.pullbackBraided`: the braided monoidal structure of `f^*`
  on sheaves of modules.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackBraided`,
  `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalBraided`: the braided monoidal
  structure of `Lf^*`, for the two forms of the derived tensor product.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal_δ_braiding`: the
  comparison `Lf^*(K ⊗^L M) ⟶ Lf^* K ⊗^L Lf^* M` is compatible with the symmetries.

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

/-- The comparison `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` is compatible with the symmetries. -/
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

/-- The pullback `f^*` of sheaves of modules is a braided monoidal functor. -/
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

/-- The derived pullback `D(O_Y) ⥤ D(O_X)` is a braided monoidal functor, for the monoidal
structures `derivedMonoidal`. -/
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

/-- The derived pullback `D(O_Y) ⥤ D(O_X)` is a braided monoidal functor, for the monoidal
structures `canonicalDerivedMonoidal`. -/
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

/-- Let `δ(K, M) : Lf^*(K ⊗^L M) ⟶ Lf^* K ⊗^L Lf^* M` be the comparison and `β` the symmetries. Then
`Lf^*(β_{K,M}) ≫ δ(M, K) = δ(K, M) ≫ β_{Lf^*K, Lf^*M}`. -/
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
