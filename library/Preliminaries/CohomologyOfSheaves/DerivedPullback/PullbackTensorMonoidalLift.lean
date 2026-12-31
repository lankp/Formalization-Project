/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorMonoidalLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TotalTensorComplexAlongAComposite
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal

/-!
# The pullback of a total tensor product and monoidal structures on the pullback

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. Suppose that `f^*` has a monoidal
structure whose morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` is the canonical comparison. Then the
isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` is the one of the induced monoidal structure on
complexes.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.IsComparisonTensorator`: the condition on the monoidal
  structure.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso_eq`: the isomorphisms
  agree.
* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso_rightUnitor`: the
  compatibility with the right unitors.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedPullbackTensor

section Monoidal

variable (Z : RingedSpace.{u, u})

/-- The monoidal structure on `Mod(O_Z)` whose tensor product is the tensor product sheaf. -/
@[instance_reducible] local instance monoidalModules :
    MonoidalCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  SheafOfModules.monoidalCategorySheafTensor Z.sheaf

/-- The symmetry of that structure. -/
@[instance_reducible] local instance symmetricModules :
    SymmetricCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  SheafOfModules.symmetricCategorySheafTensor Z.sheaf

/-- That structure is additive in each variable. -/
local instance monoidalPreadditiveModules :
    MonoidalPreadditive (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  SheafOfModules.monoidalPreadditiveSheafTensor Z.sheaf

/-- That structure is closed. -/
@[instance_reducible] local instance monoidalClosedModules :
    MonoidalClosed (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  SheafOfModules.monoidalClosedSheafTensor Z.sheaf

/-- The coproducts over the antidiagonals that form the tensor product of two graded objects of
`O_Z`-modules exist. -/
local instance hasTensorModules :
    ∀ A B : GradedObject ℤ (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z),
      GradedObject.HasTensor A B :=
  fun _ _ ↦ inferInstance

/-- The total tensor product of complexes of `O_Z`-modules. -/
@[instance_reducible] local instance monoidalComplexes :
    MonoidalCategory
      (CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :=
  HomologicalComplex.monoidalCategory _ _

attribute [local instance] modulePullback_preservesAntidiagonalCoproducts

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [(DCAG.KFlat.modulePullback f).Monoidal]

/-- The condition that the morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` of a monoidal structure of `f^*` is
the canonical comparison. It is reducible since it only abbreviates an equation. -/
abbrev IsComparisonTensorator : Prop :=
  ∀ A B : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y,
    δ (DCAG.KFlat.modulePullback f) A B = (comparisonAppIso f A B).hom

/-- The degreewise comparison fed to `mapBifunctorTotalIso` by the tensorator of the lift is the
degreewise comparison of [Stacks, Tag 01CD]. -/
theorem mapHomologicalComplexTensorComparison_eq (hδ : IsComparisonTensorator f)
    (A B : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) :
    Functor.mapHomologicalComplexTensorComparison (DCAG.KFlat.modulePullback f) A B =
      comparisonAppIso f A B :=
  Iso.ext (hδ A B)

/-- The inverse of the degreewise comparison of [Stacks, Tag 01CD] is the tensorator of the
monoidal structure carried by `f^*`. -/
theorem comparisonAppIso_inv_eq (hδ : IsComparisonTensorator f)
    (A B : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) :
    (comparisonAppIso f A B).inv = μ (DCAG.KFlat.modulePullback f) A B :=
  congrArg Iso.inv (mapHomologicalComplexTensorComparison_eq f hδ A B).symm

/-- The inverse of the isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` is the morphism of the
monoidal structure of `f^*` on complexes. -/
theorem pullbackTensorComplexIsoOfIsIso_inv_eq (hδ : IsComparisonTensorator f)
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackTensorComplexIsoOfIsIso f K L).inv = μ (pullbackComplex f) K L := by
  have : (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  have : (Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  refine (DCAG.Cohomology.DerivedPullbackTensor.ι_pullbackTensorComplexIsoOfIsIso_inv
    f K L p q n hpq).trans ?_
  refine Eq.trans ?_ (Functor.ι_mapHomologicalComplexTensorator_hom
    (DCAG.KFlat.modulePullback f) K L p q n hpq).symm
  exact congrArg (fun φ ↦ φ ≫ (DCAG.KFlat.modulePullback f).map
      (HomologicalComplex.ιMapBifunctor K L
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) (ComplexShape.up ℤ)
        p q n hpq))
    (comparisonAppIso_inv_eq f hδ (K.X p) (L.X q))

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` is the one of the monoidal structure of
`f^*` on complexes. -/
theorem pullbackTensorComplexIsoOfIsIso_eq (hδ : IsComparisonTensorator f)
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexIsoOfIsIso f K L =
      (Functor.mapHomologicalComplexTensorator (DCAG.KFlat.modulePullback f) K L).symm :=
  Iso.ext ((Iso.inv_eq_inv _ _).mp (pullbackTensorComplexIsoOfIsIso_inv_eq f hδ K L))

/-- The components of the inverse of `pullbackTensorComplexNatIso` are the morphisms of the monoidal
structure of `f^*` on complexes. -/
theorem pullbackTensorComplexNatIso_inv_app_eq (hδ : IsComparisonTensorator f)
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackTensorComplexNatIso f).inv.app (K, L) = μ (pullbackComplex f) K L :=
  pullbackTensorComplexIsoOfIsIso_inv_eq f hδ K L

/-! ### The compatibility with the right unitors -/

/-- The morphism `Tot(f^* K ⊗ f^* O_Y) ⟶ f^* Tot(K ⊗ O_Y)` is compatible with the right unitors and
the isomorphism `f^* O_Y ≅ O_X`. -/
theorem pullbackTensorComplexIsoOfIsIso_rightUnitor (hδ : IsComparisonTensorator f)
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (ρ_ ((pullbackComplex f).obj K)).hom =
      (pullbackComplex f).obj K ◁ ε (pullbackComplex f) ≫
        (pullbackTensorComplexIsoOfIsIso f K
            (𝟙_ (CochainComplex
              (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ))).inv ≫
          (pullbackComplex f).map (ρ_ K).hom := by
  rw [pullbackTensorComplexIsoOfIsIso_inv_eq f hδ]
  exact Functor.mapHomologicalComplexTensorator_right_unitality
    (DCAG.KFlat.modulePullback f) K

end Monoidal

end DCAG.Cohomology.DerivedPullbackTensor

end
