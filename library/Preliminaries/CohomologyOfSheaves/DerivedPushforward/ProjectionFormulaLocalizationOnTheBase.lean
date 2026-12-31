/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
ProjectionFormulaLocalizationOnTheBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectionFormulaOpenImmersionBaseChange
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion

/-!
# The projection morphism after base change

Let `g' ≫ f = f' ≫ g` be a commutative square of ringed spaces, with `f : X ⟶ Y`, `f' : X' ⟶ Y'`,
`g : Y' ⟶ Y` and `g' : X' ⟶ X`. If the base change maps at `E` and at `E ⊗^L Lf^* K` are
isomorphisms and the projection morphism of `f'` at `Lg'^* E` and `Lg^* K` is one, then `Lg^*`
carries the projection morphism of `f` at `E` and `K` to an isomorphism.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.isIso_derivedPullback_map_projectionFormulaMap`: the
  statement.

## References

* [Stacks Project, Tag 0B6B](https://stacks.math.columbia.edu/tag/0B6B)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces DCAG.DerivedTensor.RingedSite

namespace DCAG.Cohomology.DerivedProjectionFormula

universe u

attribute [local instance] HasDerivedCategory.standard

section RingedSpaces

variable {X' X Y' Y : RingedSpace.{u, u}} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
  (sq : g' ≫ f = f' ≫ g)
  [HasSheafify (Opens.grothendieckTopology X'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `g' ≫ f = f' ≫ g` be a commutative square of ringed spaces, with `f : X ⟶ Y`,
`f' : X' ⟶ Y'`, `g : Y' ⟶ Y` and `g' : X' ⟶ X`. If the base change maps at `E` and at `E ⊗^L Lf^* K`
and the projection morphism of `f'` at `Lg'^* E` and `Lg^* K` are isomorphisms, then so is the image
under `Lg^*` of the projection morphism of `f` at `E` and `K`. -/
theorem isIso_derivedPullback_map_projectionFormulaMap
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (hbcE : IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g' f' f g sq E))
    (hbc : IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g' f' f g sq
      ((Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).obj
        (E, (derivedPullback f).obj K))))
    (hproj : IsIso (projectionFormulaMap f' ((derivedPullback g').obj E)
      ((derivedPullback g).obj K))) :
    IsIso ((derivedPullback g).map (projectionFormulaMap f E K)) :=
  isIso_map_of_projectionFormulaBaseChangeSquare
    (hsq := projectionFormulaMap_derivedBaseChangeMap g' f' f g sq E K)
    (hαg := ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso g).app
      ((derivedPushforward f).obj E, K)).isIso_hom)
    (hαg' := ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso g').app
      (E, (derivedPullback f).obj K)).isIso_hom)
    (hbcE := hbcE) (hbc := hbc) (hc := ((derivedPullbackSquareIso g' f' f g sq).app K).isIso_inv)
    (hp' := hproj)

end RingedSpaces

end DCAG.Cohomology.DerivedProjectionFormula

end
