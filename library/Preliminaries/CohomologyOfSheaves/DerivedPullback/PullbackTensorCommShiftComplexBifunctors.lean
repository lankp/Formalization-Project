/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/
PullbackTensorCommShiftComplexBifunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.CurryPostcomp
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftTwo

/-!
# The bifunctors on complexes of the comparison of derived pullback and tensor product

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For complexes `K` and `L` of
`O_Y`-modules there are morphisms from `Lf^*(K ⊗^L L)` and from `Lf^* K ⊗^L Lf^* L` to
`f^* Tot(K ⊗ L)`. The three bifunctors, and the bifunctors `K ⊗^L L` and `Tot(K ⊗ L)` on one ringed
space, are given in curried form, with their commutation with the shifts in each variable.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.curriedComplexesPullbackOfTensor`,
  `DCAG.Cohomology.DerivedPullbackTensor.curriedComplexesTensorOfPullbacks`,
  `DCAG.Cohomology.DerivedPullbackTensor.curriedComplexesTotalPullback`: the three bifunctors.
* `DCAG.Cohomology.DerivedPullbackTensor.curriedComplexesDerivedTensor`,
  `DCAG.Cohomology.DerivedPullbackTensor.curriedComplexesTotal`: the bifunctors on one ringed space.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules)

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

/-- The bifunctor `Tot(- ⊗ -)` on complexes of `O_Z`-modules. It is reducible since it only
abbreviates the bifunctor on complexes given by the tensor product. -/
abbrev tensorComplexBifunctorOn (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    CochainComplex (Modules Z) ℤ ⥤ CochainComplex (Modules Z) ℤ ⥤
      CochainComplex (Modules Z) ℤ :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).map₂CochainComplex

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### `Lf^*(Q(-) ⊗^L Q(-))`, curried -/

/-- The bifunctor `(K, L) ↦ Lf^*(K ⊗^L L)` on complexes of `O_Y`-modules, in curried form. -/
def curriedComplexesPullbackOfTensor :
    CochainComplex (Modules Y) ℤ ⥤ CochainComplex (Modules Y) ℤ ⥤
      DerivedCategory (Modules X) :=
  DerivedCategory.Q ⋙ (curriedPullbackOfTensor f ⋙
    (Functor.whiskeringLeft _ (DerivedCategory (Modules Y)) (DerivedCategory (Modules X))).obj
      DerivedCategory.Q)

/-- The bifunctor `Lf^*(- ⊗^L -)` on complexes commutes with the shifts in both variables. -/
@[instance_reducible]
def curriedComplexesPullbackOfTensorCommShift₂Int :
    (curriedComplexesPullbackOfTensor f).CommShift₂Int :=
  haveI := curriedPullbackOfTensorCommShift₂Int f
  inferInstanceAs ((DerivedCategory.Q ⋙ (curriedPullbackOfTensor f ⋙
    (Functor.whiskeringLeft _ (DerivedCategory (Modules Y))
      (DerivedCategory (Modules X))).obj DerivedCategory.Q)).CommShift₂Int)

/-- The bifunctor `curriedComplexesPullbackOfTensor f` is the curried form of
`(Q × Q) ⋙ pullbackOfTensor f`. -/
def curryComplexesPullbackOfTensorIso :
    curriedComplexesPullbackOfTensor f ≅
      Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ pullbackOfTensor f) :=
  Functor.isoWhiskerLeft DerivedCategory.Q
      (Functor.isoWhiskerRight (curryPullbackOfTensorIso f)
        ((Functor.whiskeringLeft _ (DerivedCategory (Modules Y))
          (DerivedCategory (Modules X))).obj DerivedCategory.Q)) ≪≫
    (Functor.curryObjProdComp DerivedCategory.Q DerivedCategory.Q (pullbackOfTensor f)).symm

/-- The curried form of `(Q × Q) ⋙ pullbackOfTensor f` commutes with the shifts in both
variables. -/
@[instance_reducible]
def curryComplexesPullbackOfTensorCommShift₂Int :
    (Functor.curry.obj
      (DerivedCategory.Q.prod DerivedCategory.Q ⋙ pullbackOfTensor f)).CommShift₂Int :=
  haveI := curriedComplexesPullbackOfTensorCommShift₂Int f
  Functor.CommShift₂.ofIsoInt (curryComplexesPullbackOfTensorIso f)

/-! ### `Lf^*(Q(-)) ⊗^L Lf^*(Q(-))`, curried -/

/-- The bifunctor `(K, L) ↦ Lf^* K ⊗^L Lf^* L` on complexes of `O_Y`-modules, in curried form. -/
def curriedComplexesTensorOfPullbacks :
    CochainComplex (Modules Y) ℤ ⥤ CochainComplex (Modules Y) ℤ ⥤
      DerivedCategory (Modules X) :=
  DerivedCategory.Q ⋙ (curriedTensorOfPullbacks f ⋙
    (Functor.whiskeringLeft _ (DerivedCategory (Modules Y)) (DerivedCategory (Modules X))).obj
      DerivedCategory.Q)

/-- The bifunctor `Lf^*(-) ⊗^L Lf^*(-)` on complexes commutes with the shifts in both variables. -/
@[instance_reducible]
def curriedComplexesTensorOfPullbacksCommShift₂Int :
    (curriedComplexesTensorOfPullbacks f).CommShift₂Int :=
  haveI := curriedTensorOfPullbacksCommShift₂Int f
  inferInstanceAs ((DerivedCategory.Q ⋙ (curriedTensorOfPullbacks f ⋙
    (Functor.whiskeringLeft _ (DerivedCategory (Modules Y))
      (DerivedCategory (Modules X))).obj DerivedCategory.Q)).CommShift₂Int)

/-- The bifunctor `curriedComplexesTensorOfPullbacks f` is the curried form of
`(Q × Q) ⋙ tensorOfPullbacks f`. -/
def curryComplexesTensorOfPullbacksIso :
    curriedComplexesTensorOfPullbacks f ≅
      Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ tensorOfPullbacks f) :=
  Functor.isoWhiskerLeft DerivedCategory.Q
      (Functor.isoWhiskerRight (curryTensorOfPullbacksIso f)
        ((Functor.whiskeringLeft _ (DerivedCategory (Modules Y))
          (DerivedCategory (Modules X))).obj DerivedCategory.Q)) ≪≫
    (Functor.curryObjProdComp DerivedCategory.Q DerivedCategory.Q (tensorOfPullbacks f)).symm

/-- The curried form of `(Q × Q) ⋙ tensorOfPullbacks f` commutes with the shifts in both
variables. -/
@[instance_reducible]
def curryComplexesTensorOfPullbacksCommShift₂Int :
    (Functor.curry.obj
      (DerivedCategory.Q.prod DerivedCategory.Q ⋙ tensorOfPullbacks f)).CommShift₂Int :=
  haveI := curriedComplexesTensorOfPullbacksCommShift₂Int f
  Functor.CommShift₂.ofIsoInt (curryComplexesTensorOfPullbacksIso f)

/-! ### `Q(f^*Tot(- ⊗ -))`, curried -/

/-- The bifunctor `(K, L) ↦ Q(f^* Tot(K ⊗ L))` on complexes of `O_Y`-modules, in curried form. -/
def curriedComplexesTotalPullback :
    CochainComplex (Modules Y) ℤ ⥤ CochainComplex (Modules Y) ℤ ⥤
      DerivedCategory (Modules X) :=
  tensorComplexBifunctorOn Y ⋙
    (Functor.whiskeringRight _ _ _).obj (pullbackComplex f ⋙ DerivedCategory.Q)

/-- The bifunctor `Q(f^* Tot(- ⊗ -))` commutes with the shifts in both variables. -/
@[instance_reducible]
def curriedComplexesTotalPullbackCommShift₂Int :
    (curriedComplexesTotalPullback f).CommShift₂Int :=
  Functor.CommShift₂.postcompInt (tensorComplexBifunctorOn Y)
    (pullbackComplex f ⋙ DerivedCategory.Q)

/-- The bifunctor `curriedComplexesTotalPullback f` is the curried form of `Tot ⋙ f^* ⋙ Q`. -/
def curryComplexesTotalPullbackIso :
    curriedComplexesTotalPullback f ≅
      Functor.curry.obj
        (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) ⋙
          pullbackComplex f ⋙ DerivedCategory.Q) :=
  Functor.curryObjUncurryObjCompIso (tensorComplexBifunctorOn Y)
    (pullbackComplex f ⋙ DerivedCategory.Q)

/-- The curried form of `Tot ⋙ f^* ⋙ Q` commutes with the shifts in both variables. -/
@[instance_reducible]
def curryComplexesTotalPullbackCommShift₂Int :
    (Functor.curry.obj
      (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) ⋙
        pullbackComplex f ⋙ DerivedCategory.Q)).CommShift₂Int :=
  haveI := curriedComplexesTotalPullbackCommShift₂Int f
  Functor.CommShift₂.ofIsoInt (curryComplexesTotalPullbackIso f)

/-! ### The derived and the total tensor product on one ringed space -/

section OneSpace

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The bifunctor `(K, L) ↦ K ⊗^L L` on complexes of `O_Z`-modules, in curried form. -/
def curriedComplexesDerivedTensor :
    CochainComplex (Modules Z) ℤ ⥤ CochainComplex (Modules Z) ℤ ⥤
      DerivedCategory (Modules Z) :=
  DerivedCategory.Q ⋙ (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf ⋙
    (Functor.whiskeringLeft _ (DerivedCategory (Modules Z)) (DerivedCategory (Modules Z))).obj
      DerivedCategory.Q)

/-- The bifunctor `- ⊗^L -` on complexes commutes with the shifts in both variables. -/
@[instance_reducible]
def curriedComplexesDerivedTensorCommShift₂Int :
    (curriedComplexesDerivedTensor Z).CommShift₂Int :=
  haveI := derivedTensorCommShift₂Int Z
  inferInstanceAs ((DerivedCategory.Q ⋙
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf ⋙
      (Functor.whiskeringLeft _ (DerivedCategory (Modules Z))
        (DerivedCategory (Modules Z))).obj DerivedCategory.Q)).CommShift₂Int)

/-- The bifunctor `curriedComplexesDerivedTensor Z` is the curried form of `(Q × Q) ⋙ (- ⊗^L -)`. -/
def curryComplexesDerivedTensorIso :
    curriedComplexesDerivedTensor Z ≅
      Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)) :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (by simp [curriedComplexesDerivedTensor]))
    (fun _ ↦ by
      ext
      simp [curriedComplexesDerivedTensor])

/-- The curried form of `(Q × Q) ⋙ (- ⊗^L -)` commutes with the shifts in both variables. -/
@[instance_reducible]
def curryComplexesDerivedTensorCommShift₂Int :
    (Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).CommShift₂Int :=
  haveI := curriedComplexesDerivedTensorCommShift₂Int Z
  Functor.CommShift₂.ofIsoInt (curryComplexesDerivedTensorIso Z)

/-- The bifunctor `(K, L) ↦ Q(Tot(K ⊗ L))` on complexes of `O_Z`-modules, in curried form. -/
def curriedComplexesTotal :
    CochainComplex (Modules Z) ℤ ⥤ CochainComplex (Modules Z) ℤ ⥤
      DerivedCategory (Modules Z) :=
  tensorComplexBifunctorOn Z ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q

/-- The bifunctor `Q(Tot(- ⊗ -))` commutes with the shifts in both variables. -/
@[instance_reducible]
def curriedComplexesTotalCommShift₂Int :
    (curriedComplexesTotal Z).CommShift₂Int :=
  Functor.CommShift₂.postcompInt (tensorComplexBifunctorOn Z) DerivedCategory.Q

/-- The bifunctor `curriedComplexesTotal Z` is the curried form of `Tot ⋙ Q`. -/
def curryComplexesTotalIso :
    curriedComplexesTotal Z ≅
      Functor.curry.obj
        (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf) ⋙
          DerivedCategory.Q) :=
  Functor.curryObjUncurryObjCompIso (tensorComplexBifunctorOn Z) DerivedCategory.Q

/-- The curried form of `Tot ⋙ Q` commutes with the shifts in both variables. -/
@[instance_reducible]
def curryComplexesTotalCommShift₂Int :
    (Functor.curry.obj
      (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf) ⋙
        DerivedCategory.Q)).CommShift₂Int :=
  haveI := curriedComplexesTotalCommShift₂Int Z
  Functor.CommShift₂.ofIsoInt (curryComplexesTotalIso Z)

end OneSpace

end DCAG.Cohomology.DerivedPullbackTensor

end
