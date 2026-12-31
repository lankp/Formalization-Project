/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/DerivedPullbackKFlatMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.ReseatFunctorBraided
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackMonoidal
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComplexCoherence
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatMonoidalFunctor

/-!
# Derived pullback is monoidal, by K-flat complexes

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The pullback `f^*` of complexes
preserves K-flat complexes, and `Lf^*` is computed on them by `f^*`. Hence the derived pullback is a
monoidal functor `D(O_Y) ⥤ D(O_X)`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatIso`: on K-flat complexes, `Lf^*` is
  degreewise pullback.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackKFlatMonoidal`,
  `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal`: the monoidal structure
  of `Lf^*`, for the two forms of the derived tensor product.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.kFlat_pullbackComplex`: the pullback of a K-flat complex is
  K-flat.

## References

* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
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

/-- The category of sheaves of modules over the structure sheaf of a ringed space `Z` is
abelian. -/
@[instance_reducible] local instance abelianStructureSheafRing (Z : RingedSpace.{u, u}) :
    Abelian (SheafOfModules.{u} (structureSheafRing Z)) :=
  _root_.SheafOfModules.instAbelian (structureSheafRing Z)

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The pullback of a K-flat complex along a morphism of ringed spaces is K-flat. See
[Stacks, Tag 06YC]. -/
theorem kFlat_pullbackComplex
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : KFlat (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y))
      K) :
    KFlat (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X))
      ((pullbackComplex f).obj K) :=
  DCAG.SheafOfModules.KFlatPullback.kFlat_modulePullback f K hK

section Model

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]

/-- The derived category of `O_X`-modules, for the category
`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X`. -/
@[instance_reducible] local instance hasDerivedCategoryModulesX :
    HasDerivedCategory.{w₁} (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) :=
  inferInstanceAs (HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X)))

/-- The derived category of `O_Y`-modules, for the category
`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y`. -/
@[instance_reducible] local instance hasDerivedCategoryModulesY :
    HasDerivedCategory.{w₂} (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) :=
  inferInstanceAs (HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y)))

/-- On the K-flat objects of the homotopy category, `Lf^*` is isomorphic to degreewise pullback. -/
def derivedPullbackKFlatIso :
    kFlatQ (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) ⋙
        DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ≅
      CochainComplex.KFlatMonoidal.kFlatLift (DCAG.KFlat.modulePullback f)
          (kFlat_pullbackComplex f) ⋙
        kFlatQ (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)) :=
  have h : ∀ M, IsIso ((Functor.whiskerLeft
      (kFlatObjects
        (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y))).ι
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f)).app M) :=
    fun M ↦ DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat
      f M.obj.as M.property
  @asIso _ _ _ _ (Functor.whiskerLeft
    (kFlatObjects
      (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y))).ι
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f))
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h)

/-- The derived pullback `D(O_Y) ⥤ D(O_X)` is a monoidal functor, for the monoidal structures
`derivedMonoidal`. See [Stacks, Tag 079U]. -/
@[instance_reducible]
def derivedPullbackKFlatMonoidal :
    @Functor.Monoidal _ _ (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Y.sheaf) _ _
      (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) :=
  CochainComplex.KFlatMonoidal.derivedFunctorMonoidal (DCAG.KFlat.modulePullback f)
    (kFlat_pullbackComplex f)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution X.sheaf)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (derivedPullbackKFlatIso f)

/-- The derived pullback `D(O_Y) ⥤ D(O_X)` is a monoidal functor, for the monoidal structures
`canonicalDerivedMonoidal`. Their tensor product is the derived tensor product and their unit is the
structure sheaf in degree zero. See [Stacks, Tag 079U]. -/
@[instance_reducible]
def derivedPullbackCanonicalMonoidal :
    @Functor.Monoidal _ _ (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf)
      _ _ (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) :=
  @MonoidalCategory.reseatFunctorMonoidal _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Y.sheaf) _ _ _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) _ _
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (derivedPullbackKFlatMonoidal f)
    (DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso X.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.sheaf)

end Model

end DCAG.Cohomology.DerivedPullbackTensor

end
