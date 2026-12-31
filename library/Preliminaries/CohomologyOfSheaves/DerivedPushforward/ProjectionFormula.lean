/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison

/-!
# The derived projection morphism on a ringed space

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For `E` in `D(O_X)` and `K` in
`D(O_Y)` there is a canonical morphism `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)`. It corresponds to
`Lf^*(Rf_* E ⊗^L K) ≅ Lf^* Rf_* E ⊗^L Lf^* K ⟶ E ⊗^L Lf^* K`, given by the counit of `Lf^* ⊣ Rf_*`.

## Main definitions

* `DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison`: the morphism
  `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L`.
* `DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap`: the projection morphism.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_natural_left`,
  `DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_natural_right`: it is natural in
  `E` and in `K`.

## References

* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

universe u

noncomputable section

namespace DCAG.Cohomology.DerivedProjectionFormula

section Curried

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C] (T : A ⥤ B ⥤ C)

/-- The uncurried bifunctor on a morphism which is the identity in the second factor. -/
lemma uncurry_map_id_right {Z Z' : A} (u : Z ⟶ Z') (W : B) :
    (Functor.uncurry.obj T).map (u ×ₘ 𝟙 W) = (T.map u).app W := by
  simp

/-- The uncurried bifunctor on a morphism which is the identity in the first factor. -/
lemma uncurry_map_id_left (Z : A) {W W' : B} (v : W ⟶ W') :
    (Functor.uncurry.obj T).map (𝟙 Z ×ₘ v) = (T.obj Z).map v := by
  simp

variable {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) (TA : A ⥤ A ⥤ A) (TB : B ⥤ B ⥤ B)
  (α : Functor.uncurry.obj TA ⋙ L ⟶ L.prod L ⋙ Functor.uncurry.obj TB)

/-- Naturality of the abstract adjunction-tensor morphism in the first argument, with both
bifunctors written in curried form. -/
private lemma adjunctionTensorMap_natural_left_curried {G G' : B} (g : G ⟶ G') (H : A) :
    (TA.map (R.map g)).app H ≫ CategoryTheory.adjunctionTensorMap
        adj (Functor.uncurry.obj TA) (Functor.uncurry.obj TB) α G' H =
      CategoryTheory.adjunctionTensorMap
          adj (Functor.uncurry.obj TA) (Functor.uncurry.obj TB) α G H ≫
        R.map ((TB.map g).app (L.obj H)) := by
  simpa [uncurry_map_id_right] using CategoryTheory.adjunctionTensorMap_natural
    adj (Functor.uncurry.obj TA) (Functor.uncurry.obj TB) α g (𝟙 H)

/-- Naturality of the abstract adjunction-tensor morphism in the second argument, with both
bifunctors written in curried form. -/
private lemma adjunctionTensorMap_natural_right_curried (G : B) {H H' : A} (k : H ⟶ H') :
    (TA.obj (R.obj G)).map k ≫ CategoryTheory.adjunctionTensorMap
        adj (Functor.uncurry.obj TA) (Functor.uncurry.obj TB) α G H' =
      CategoryTheory.adjunctionTensorMap
          adj (Functor.uncurry.obj TA) (Functor.uncurry.obj TB) α G H ≫
        R.map ((TB.obj G).map (L.map k)) := by
  simpa [uncurry_map_id_left] using CategoryTheory.adjunctionTensorMap_natural
    adj (Functor.uncurry.obj TA) (Functor.uncurry.obj TB) α (𝟙 G) k

end Curried

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The type of natural morphisms `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L`. It is reducible since it only
abbreviates a type of natural transformations. -/
abbrev PullbackTensorComparison :=
  Functor.uncurry.obj
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf) ⋙
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ⟶
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).prod
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) ⋙
      Functor.uncurry.obj
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)

/-- The canonical morphism `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L`, natural in `K` and `L`. It is
reducible since it only abbreviates a component of `derivedPullbackTensorIso`. -/
abbrev pullbackTensorComparison : PullbackTensorComparison f :=
  (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso f).hom

/-- Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For `E` in `D(O_X)` and `K` in
`D(O_Y)`, this is the canonical morphism `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)`. See
[Stacks, Tag 0B53]. -/
@[stacks 0B53 "the morphism"]
def projectionFormulaMap
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj E)).obj K ⟶
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj K)) :=
  CategoryTheory.adjunctionTensorMap
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
    (Functor.uncurry.obj
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
    (Functor.uncurry.obj
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
    (pullbackTensorComparison f) E K

/-- The derived projection-formula morphism is the abstract adjunction-tensor morphism for the
derived adjunction `Lf^* ⊣ Rf_*` and the two derived tensor products. -/
theorem projectionFormulaMap_eq
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    projectionFormulaMap f E K =
      CategoryTheory.adjunctionTensorMap
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
        (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
        (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
        (pullbackTensorComparison f) E K :=
  rfl

/-- The derived projection-formula morphism is natural in the derived module on the source. -/
@[stacks 0B53 "natural in the first variable"]
theorem projectionFormulaMap_natural_left
    {E E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : E ⟶ E')
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).map
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).map e)).app K ≫
        projectionFormulaMap f E' K =
      projectionFormulaMap f E K ≫
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).map
          (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).map e).app
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj K)) :=
  adjunctionTensorMap_natural_left_curried
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)
    (pullbackTensorComparison f) e K

/-- The derived projection-formula morphism is natural in the derived module on the target. -/
@[stacks 0B53 "natural in the second variable"]
theorem projectionFormulaMap_natural_right
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    {K K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))}
    (k : K ⟶ K') :
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj E)).map k ≫
        projectionFormulaMap f E K' =
      projectionFormulaMap f E K ≫
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).map
          (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).map
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map k)) :=
  adjunctionTensorMap_natural_right_curried
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)
    (pullbackTensorComparison f) E k

end DCAG.Cohomology.DerivedProjectionFormula

end

end
