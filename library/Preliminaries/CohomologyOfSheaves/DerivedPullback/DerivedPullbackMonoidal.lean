/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/DerivedPullbackMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComplexCoherence
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatMonoidalFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.MapDerivedCategoryMonoidal

/-!
# The monoidal structure of the derived pullback for K-flat tensor products

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The derived pullback
`Lf^* : D(O_Y) ⥤ D(O_X)` is a monoidal functor for the derived tensor products defined by K-flat
complexes. On K-flat complexes it is the degreewise pullback, with its comparison
`f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackMonoidal.kFlatComparison`: on K-flat complexes, the derived
  pullback is the degreewise pullback.
* `DCAG.Cohomology.DerivedPullbackMonoidal.derivedPullbackMonoidal`: the monoidal structure.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Limits
open CochainComplex.KFlatBifunctor

universe w w' u

namespace DCAG.Cohomology.DerivedPullbackMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (structureSheafRing Y))]

attribute [local instance] DCAG.Cohomology.DerivedPullbackTensor.monoidalModules

/-- The symmetric monoidal structure on sheaves of `O_Z`-modules given by the sheaf tensor product.
-/
@[instance_reducible] local instance symmetricModules (Z : RingedSpace.{u, u}) :
    SymmetricCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  SheafOfModules.symmetricCategorySheafTensor Z.sheaf

/-- The sheaf tensor product of sheaves of `O_Z`-modules is additive in each variable. -/
local instance monoidalPreadditiveModules (Z : RingedSpace.{u, u}) :
    MonoidalPreadditive (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  SheafOfModules.monoidalPreadditiveSheafTensor Z.sheaf

/-- The closed monoidal structure on sheaves of `O_Z`-modules for the sheaf tensor product. -/
@[instance_reducible] local instance monoidalClosedModules (Z : RingedSpace.{u, u}) :
    MonoidalClosed (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  SheafOfModules.monoidalClosedSheafTensor Z.sheaf

/-- Any two `ℤ`-graded objects in sheaves of `O_Z`-modules have a tensor product. -/
local instance hasTensorModules (Z : RingedSpace.{u, u}) :
    ∀ A B : GradedObject ℤ (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z),
      GradedObject.HasTensor A B :=
  fun _ _ ↦ inferInstance

attribute [local instance] DCAG.Cohomology.DerivedPullbackTensor.monoidalComplexes

/-- The symmetric monoidal structure on cochain complexes of sheaves of `O_Z`-modules induced by the
sheaf tensor product. -/
@[instance_reducible] local instance symmetricComplexes (Z : RingedSpace.{u, u}) :
    SymmetricCategory
      (CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :=
  CochainComplex.symmetricCategory _

attribute [local instance]
  DCAG.Cohomology.DerivedPullbackTensor.modulePullback_preservesAntidiagonalCoproducts

/-- The derived category of `O_Y`-modules, for the category of modules used by the tensor
product. -/
local instance hasDerivedCategoryY :
    HasDerivedCategory.{w'} (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) :=
  inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (structureSheafRing Y)))

/-- The derived category of `O_X`-modules, for the category of modules used by the tensor
product. -/
local instance hasDerivedCategoryX :
    HasDerivedCategory.{w} (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) :=
  inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing X)))

attribute [local instance] DCAG.Cohomology.DerivedPullbackTensor.liftMonoidal

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (structureSheafRing Y))] in
/-- The degreewise pullback preserves K-flatness, read at `curriedTensor`. -/
theorem kFlat_pullback
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : KFlat (curriedTensor _) K) :
    KFlat (curriedTensor _)
      (((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  DCAG.SheafOfModules.KFlatPullback.kFlat_modulePullback f K hK

/-- On the K-flat objects of the homotopy category, the derived pullback is isomorphic to the
degreewise pullback. -/
def kFlatComparison :
    kFlatQ (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) ⋙
        DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ≅
      CochainComplex.KFlatMonoidal.kFlatLift (DCAG.KFlat.modulePullback f) (kFlat_pullback f) ⋙
        kFlatQ (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)) :=
  NatIso.ofComponents
    (fun P ↦ @asIso _ _ _ _
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app P.obj)
      (by
        obtain ⟨⟨K⟩, hK⟩ := P
        exact DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat
          f K hK))
    (fun g ↦
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).naturality
        g.hom)

/-- The derived pullback `Lf^* : D(O_Y) ⥤ D(O_X)` is a monoidal functor for the derived tensor
products `CochainComplex.KFlatMonoidal.derivedMonoidal`. See [Stacks, Tag 079U]. -/
@[instance_reducible]
def derivedPullbackMonoidal :
    @Functor.Monoidal _ _
      (CochainComplex.KFlatMonoidal.derivedMonoidal
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)
        (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution Y.sheaf)) _ _
      (CochainComplex.KFlatMonoidal.derivedMonoidal
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)
        (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution X.sheaf))
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) :=
  CochainComplex.KFlatMonoidal.derivedFunctorMonoidal (DCAG.KFlat.modulePullback f)
    (kFlat_pullback f)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution X.sheaf)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) (kFlatComparison f)

end DCAG.Cohomology.DerivedPullbackMonoidal
