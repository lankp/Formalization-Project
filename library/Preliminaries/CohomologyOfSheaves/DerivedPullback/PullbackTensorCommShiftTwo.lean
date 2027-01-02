/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorCommShiftTwo

/-!
# Derived pullback, tensor products and shifts in both variables

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is one of bifunctors on `D(O_Y)`. Both are given in curried
form, with their commutation with the shifts in each variable, and so are their restrictions to
K-flat complexes.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.curriedPullbackOfTensor`,
  `DCAG.Cohomology.DerivedPullbackTensor.curriedTensorOfPullbacks`: the bifunctors `Lf^*(K ⊗^L L)`
  and `Lf^* K ⊗^L Lf^* L`.
* `DCAG.Cohomology.DerivedPullbackTensor.curriedModelsPullbackOfTensor`,
  `DCAG.Cohomology.DerivedPullbackTensor.curriedModelsTensorOfPullbacks`: their restrictions to
  K-flat complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.ModelsComparisonCommShift₂`: the condition that the
  isomorphism on K-flat complexes commutes with the shifts.

## Implementation notes

The derived pullback uses the sheaf of rings `structureSheafRing Y`, and the derived tensor product
uses `DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf`. The two are equal by definition. The local
reducibility attributes of this file identify them in instance search.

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

/-- The derived pullback is an additive functor. -/
theorem derivedPullbackAdditive {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).Additive :=
  inferInstance

/-! ### The derived tensor product of a ringed space -/

/-- The derived tensor product on a ringed space commutes with the shifts in both variables. -/
@[instance_reducible]
def derivedTensorCommShift₂Int (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).CommShift₂Int :=
  DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorCommShift₂Int Z.sheaf

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### `Lf^*(- ⊗^L -)`, curried -/

/-- The bifunctor `(K, L) ↦ Lf^*(K ⊗^L L)` on `D(O_Y)`, in curried form. -/
def curriedPullbackOfTensor :
    DerivedCategory (Modules Y) ⥤ DerivedCategory (Modules Y) ⥤ DerivedCategory (Modules X) :=
  DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf ⋙
    (Functor.whiskeringRight (DerivedCategory (Modules Y)) (DerivedCategory (Modules Y))
      (DerivedCategory (Modules X))).obj
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)

/-- The bifunctor `Lf^*(- ⊗^L -)` commutes with the shifts in both variables. -/
@[instance_reducible]
def curriedPullbackOfTensorCommShift₂Int : (curriedPullbackOfTensor f).CommShift₂Int :=
  haveI := DCAG.Cohomology.KFlatDerivedPullback.instCommShiftDerivedPullback f
  haveI := derivedPullbackAdditive f
  haveI := derivedTensorCommShift₂Int Y
  Functor.CommShift₂.postcompInt
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)

/-- The bifunctor `curriedPullbackOfTensor f` is the curried form of `pullbackOfTensor f`. -/
def curryPullbackOfTensorIso :
    curriedPullbackOfTensor f ≅ Functor.curry.obj (pullbackOfTensor f) :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (by simp [curriedPullbackOfTensor]))
    (fun _ ↦ by ext; simp [curriedPullbackOfTensor])

/-! ### `Lf^*(-) ⊗^L Lf^*(-)`, curried -/

/-- The bifunctor `(K, L) ↦ Lf^* K ⊗^L Lf^* L` on `D(O_Y)`, in curried form. -/
def curriedTensorOfPullbacks :
    DerivedCategory (Modules Y) ⥤ DerivedCategory (Modules Y) ⥤ DerivedCategory (Modules X) :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ⋙
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf ⋙
      (Functor.whiskeringLeft (DerivedCategory (Modules Y)) (DerivedCategory (Modules X))
        (DerivedCategory (Modules X))).obj
          (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f))

/-- The bifunctor `Lf^*(-) ⊗^L Lf^*(-)` commutes with the shifts in both variables. -/
@[instance_reducible]
def curriedTensorOfPullbacksCommShift₂Int : (curriedTensorOfPullbacks f).CommShift₂Int :=
  haveI := DCAG.Cohomology.KFlatDerivedPullback.instCommShiftDerivedPullback f
  haveI := derivedPullbackAdditive f
  haveI := derivedTensorCommShift₂Int X
  Functor.CommShift₂.precomp₁
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf ⋙
      (Functor.whiskeringLeft (DerivedCategory (Modules Y)) (DerivedCategory (Modules X))
        (DerivedCategory (Modules X))).obj
          (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f))
    CommShift₂Setup.int

/-- The bifunctor `curriedTensorOfPullbacks f` is the curried form of `tensorOfPullbacks f`. -/
def curryTensorOfPullbacksIso :
    curriedTensorOfPullbacks f ≅ Functor.curry.obj (tensorOfPullbacks f) :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (by simp [curriedTensorOfPullbacks]))
    (fun _ ↦ by ext; simp [curriedTensorOfPullbacks])

/-! ### The restrictions to K-flat complexes -/

/-- The bifunctor `(K, L) ↦ Lf^*(K ⊗^L L)` on the K-flat objects of the homotopy category. -/
def curriedModelsPullbackOfTensor :
    (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory ⥤
      (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory ⥤
      DerivedCategory (Modules X) :=
  kFlatQY (Y := Y) ⋙ (curriedPullbackOfTensor f ⋙
    (Functor.whiskeringLeft _ (DerivedCategory (Modules Y)) (DerivedCategory (Modules X))).obj
      (kFlatQY (Y := Y)))

/-- The bifunctor `(K, L) ↦ Lf^* K ⊗^L Lf^* L` on the K-flat objects of the homotopy category. -/
def curriedModelsTensorOfPullbacks :
    (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory ⥤
      (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory ⥤
      DerivedCategory (Modules X) :=
  kFlatQY (Y := Y) ⋙ (curriedTensorOfPullbacks f ⋙
    (Functor.whiskeringLeft _ (DerivedCategory (Modules Y)) (DerivedCategory (Modules X))).obj
      (kFlatQY (Y := Y)))

/-- The bifunctor `Lf^*(- ⊗^L -)` on K-flat objects commutes with the shifts in both variables. -/
@[instance_reducible]
def curriedModelsPullbackOfTensorCommShift₂Int :
    (curriedModelsPullbackOfTensor f).CommShift₂Int :=
  haveI := curriedPullbackOfTensorCommShift₂Int f
  inferInstanceAs (((kFlatQY (Y := Y)) ⋙ (curriedPullbackOfTensor f ⋙
    (Functor.whiskeringLeft _ (DerivedCategory (Modules Y))
      (DerivedCategory (Modules X))).obj (kFlatQY (Y := Y)))).CommShift₂Int)

/-- The bifunctor `Lf^*(-) ⊗^L Lf^*(-)` on K-flat objects commutes with the shifts in both
variables. -/
@[instance_reducible]
def curriedModelsTensorOfPullbacksCommShift₂Int :
    (curriedModelsTensorOfPullbacks f).CommShift₂Int :=
  haveI := curriedTensorOfPullbacksCommShift₂Int f
  inferInstanceAs (((kFlatQY (Y := Y)) ⋙ (curriedTensorOfPullbacks f ⋙
    (Functor.whiskeringLeft _ (DerivedCategory (Modules Y))
      (DerivedCategory (Modules X))).obj (kFlatQY (Y := Y)))).CommShift₂Int)

/-- The bifunctor `curriedModelsPullbackOfTensor f` is the curried form of
`kFlatQPair ⋙ pullbackOfTensor f`. -/
def curryModelsPullbackOfTensorIso :
    curriedModelsPullbackOfTensor f ≅
      Functor.curry.obj (kFlatQPair (Y := Y) ⋙ pullbackOfTensor f) :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (by simp [curriedModelsPullbackOfTensor, curriedPullbackOfTensor]))
    (fun _ ↦ by
      ext
      simp [curriedModelsPullbackOfTensor, curriedPullbackOfTensor])

/-- The bifunctor `curriedModelsTensorOfPullbacks f` is the curried form of
`kFlatQPair ⋙ tensorOfPullbacks f`. -/
def curryModelsTensorOfPullbacksIso :
    curriedModelsTensorOfPullbacks f ≅
      Functor.curry.obj (kFlatQPair (Y := Y) ⋙ tensorOfPullbacks f) :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (by simp [curriedModelsTensorOfPullbacks, curriedTensorOfPullbacks]))
    (fun _ ↦ by
      ext
      simp [curriedModelsTensorOfPullbacks, curriedTensorOfPullbacks])

/-- The curried form of `kFlatQPair ⋙ pullbackOfTensor f` commutes with the shifts in both
variables. -/
@[instance_reducible]
def curryModelsPullbackOfTensorCommShift₂Int :
    (Functor.curry.obj (kFlatQPair (Y := Y) ⋙ pullbackOfTensor f)).CommShift₂Int :=
  haveI := curriedModelsPullbackOfTensorCommShift₂Int f
  Functor.CommShift₂.ofIsoInt (curryModelsPullbackOfTensorIso f)

/-- The curried form of `kFlatQPair ⋙ tensorOfPullbacks f` commutes with the shifts in both
variables. -/
@[instance_reducible]
def curryModelsTensorOfPullbacksCommShift₂Int :
    (Functor.curry.obj (kFlatQPair (Y := Y) ⋙ tensorOfPullbacks f)).CommShift₂Int :=
  haveI := curriedModelsTensorOfPullbacksCommShift₂Int f
  Functor.CommShift₂.ofIsoInt (curryModelsTensorOfPullbacksIso f)

/-! ### The condition on the comparison -/

/-- The condition that the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` on K-flat objects, in
curried form, commutes with the shifts in both variables. -/
def ModelsComparisonCommShift₂ : Prop :=
  haveI := curryModelsPullbackOfTensorCommShift₂Int f
  haveI := curryModelsTensorOfPullbacksCommShift₂Int f
  NatTrans.CommShift₂Int (Functor.curry.map (modelsComparison f).hom)

end DCAG.Cohomology.DerivedPullbackTensor

end
