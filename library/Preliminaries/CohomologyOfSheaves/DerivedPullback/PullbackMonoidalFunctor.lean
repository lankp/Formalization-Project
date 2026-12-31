/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackMonoidalFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.CoreMonoidalOplaxUnitality
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparisonAssociator
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorLeftUnitor

/-!
# The derived pullback is a monoidal functor, by the isomorphism with tensor products

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` and the isomorphism `Lf^* O_Y ≅ O_X` make the derived pullback a
monoidal functor.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCoreMonoidal`,
  `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackMonoidal`: the monoidal structure.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_associator_whiskered`: the
  compatibility with the associators.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  TopologicalSpace
open scoped CategoryTheory.Prod
open DCAG.SheafOfModules.DerivedMonoidal
open DCAG.DerivedTensor.RingedSite

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory

attribute [local implicit_reducible]
  DCAG.KFlat.modulePullback CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf
  TopCat.Sheaf TopCat.Presheaf.IsSheaf DCAG.SheafOfModules.Tensor.ringSheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.Cohomology.DerivedProjectionFormula (singleUnit derivedPullbackUnitIso
  uncurry_map_id_left uncurry_map_id_right)

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is natural in `K`. -/
theorem derivedPullbackTensorIso_hom_app_naturality_left
    {A B : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)}
    (g : A ⟶ B)
    (A' : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    (derivedPullbackTensorIso f).hom.app (A, A') ≫
        canonicalWhiskerRight X.sheaf ((derivedPullback f).map g) ((derivedPullback f).obj A') =
      (derivedPullback f).map (canonicalWhiskerRight Y.sheaf g A') ≫
        (derivedPullbackTensorIso f).hom.app (B, A') := by
  have h := (derivedPullbackTensorIso f).hom.naturality
    ((g ×ₘ 𝟙 A') : ((A, A') : _ × _) ⟶ (B, A'))
  dsimp only [Functor.comp_map, Functor.prod_map] at h
  rw [CategoryTheory.Functor.map_id, uncurry_map_id_right, uncurry_map_id_right] at h
  exact h.symm

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is natural in `L`. -/
theorem derivedPullbackTensorIso_hom_app_naturality_right
    (A' : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y))
    {A B : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)}
    (g : A ⟶ B) :
    (derivedPullbackTensorIso f).hom.app (A', A) ≫
        canonicalWhiskerLeft X.sheaf ((derivedPullback f).obj A') ((derivedPullback f).map g) =
      (derivedPullback f).map (canonicalWhiskerLeft Y.sheaf A' g) ≫
        (derivedPullbackTensorIso f).hom.app (A', B) := by
  have h := (derivedPullbackTensorIso f).hom.naturality
    ((𝟙 A' ×ₘ g) : ((A', A) : _ × _) ⟶ (A', B))
  dsimp only [Functor.comp_map, Functor.prod_map] at h
  rw [CategoryTheory.Functor.map_id, uncurry_map_id_left, uncurry_map_id_left] at h
  exact h.symm

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is compatible with the associators, written
with the whiskerings of the monoidal structure. -/
theorem derivedPullbackTensorIso_associator_whiskered
    (A B C : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    (derivedPullbackTensorIso f).hom.app
          ((Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).obj (A, B), C) ≫
        canonicalWhiskerRight X.sheaf ((derivedPullbackTensorIso f).hom.app (A, B))
            ((derivedPullback f).obj C) ≫
          canonicalAssociatorHom X.sheaf ((derivedPullback f).obj A)
            ((derivedPullback f).obj B) ((derivedPullback f).obj C) =
      (derivedPullback f).map (canonicalAssociatorHom Y.sheaf A B C) ≫
        (derivedPullbackTensorIso f).hom.app
            (A, (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).obj (B, C)) ≫
          canonicalWhiskerLeft X.sheaf ((derivedPullback f).obj A)
            ((derivedPullbackTensorIso f).hom.app (B, C)) := by
  have h := derivedPullbackTensorIso_associator f A B C
  rw [uncurry_map_id_right, uncurry_map_id_left] at h
  exact h

/-- The derived pullback is a monoidal functor for the derived tensor product, given by the
isomorphisms `Lf^* O_Y ≅ O_X` and `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`. -/
def derivedPullbackCoreMonoidal :
    @Functor.CoreMonoidal _ _ (canonicalDerivedMonoidal Y.sheaf) _ _
      (canonicalDerivedMonoidal X.sheaf) (derivedPullback f) :=
  @Functor.CoreMonoidal.mk' _ _ (canonicalDerivedMonoidal Y.sheaf) _ _
    (canonicalDerivedMonoidal X.sheaf) (derivedPullback f)
    (derivedPullbackUnitIso f).symm
    (fun A B ↦ ((derivedPullbackTensorIso f).app (A, B)).symm)
    (fun g A' ↦ derivedPullbackTensorIso_hom_app_naturality_left f g A')
    (fun A' g ↦ derivedPullbackTensorIso_hom_app_naturality_right f A' g)
    (fun A B C ↦ derivedPullbackTensorIso_associator_whiskered f A B C)
    (fun A ↦ @DCAG.CategoryTheory.Monoidal.oplax_left_unitality_of_hom
      _ _ (canonicalDerivedMonoidal Y.sheaf) _ _ (canonicalDerivedMonoidal X.sheaf)
      (derivedPullback f) (derivedPullbackUnitIso f).symm
      (fun P Q ↦ ((derivedPullbackTensorIso f).app (P, Q)).symm) A
      (derivedPullbackTensorIso_leftUnitor f A))
    (fun A ↦ @DCAG.CategoryTheory.Monoidal.oplax_right_unitality_of_hom
      _ _ (canonicalDerivedMonoidal Y.sheaf) _ _ (canonicalDerivedMonoidal X.sheaf)
      (derivedPullback f) (derivedPullbackUnitIso f).symm
      (fun P Q ↦ ((derivedPullbackTensorIso f).app (P, Q)).symm) A
      (rightUnitorCoherence_canonical f A))

/-- The derived pullback is a monoidal functor for the derived tensor product. See
[Stacks, Tag 079U]. -/
@[instance_reducible]
def derivedPullbackMonoidal :
    @Functor.Monoidal _ _ (canonicalDerivedMonoidal Y.sheaf) _ _
      (canonicalDerivedMonoidal X.sheaf) (derivedPullback f) :=
  @Functor.CoreMonoidal.toMonoidal _ _ (canonicalDerivedMonoidal Y.sheaf) _ _
    (canonicalDerivedMonoidal X.sheaf) (derivedPullback f) (derivedPullbackCoreMonoidal f)

end DCAG.Cohomology.DerivedPullbackTensor

end
