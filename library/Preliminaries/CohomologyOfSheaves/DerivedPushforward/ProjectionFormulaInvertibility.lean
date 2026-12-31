/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaInvertibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaUnit

/-!
# The projection morphism at isomorphic objects

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. If `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)`
is an isomorphism for `E` and `K`, then it is one for each pair of isomorphic objects.

## Main definitions

* `DCAG.Cohomology.DerivedProjectionFormula.singleUnit`: the structure sheaf in degree zero.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_congr_left`,
  `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_congr_right`: the statement
  in each variable.

## References

* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite

open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedProjectionFormula

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### Isomorphic objects -/

/-- If `a.hom ≫ g = f ≫ b.hom` for isomorphisms `a`, `b` and `f` is invertible, so is `g`. -/
private theorem isIso_of_square {C : Type*} [Category C] {A B A' B' : C} (a : A ≅ A')
    (b : B ≅ B') {g : A' ⟶ B'} {f : A ⟶ B} (h : a.hom ≫ g = f ≫ b.hom) [IsIso f] : IsIso g :=
  have : IsIso (f ≫ b.hom) := inferInstance
  IsIso.of_isIso_fac_left h

/-- Let `K ≅ K'`. If `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for `K`, then it is one
for `K'`. -/
theorem isIso_projectionFormulaMap_of_iso_right
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    {K K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))}
    (i : K ≅ K') (h : IsIso (projectionFormulaMap f E K)) :
    IsIso (projectionFormulaMap f E K') := by
  exact isIso_of_square
    (((derivedTensorProductFunctor Y.sheaf).obj ((derivedPushforward f).obj E)).mapIso i)
    ((derivedPushforward f).mapIso (((derivedTensorProductFunctor X.sheaf).obj E).mapIso
      ((derivedPullback f).mapIso i))) (projectionFormulaMap_natural_right f E i.hom)

/-- Invertibility of the projection-formula map depends on the target complex only through its
isomorphism class. -/
theorem isIso_projectionFormulaMap_congr_right
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    {K K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))}
    (i : K ≅ K') :
    IsIso (projectionFormulaMap f E K) ↔ IsIso (projectionFormulaMap f E K') :=
  ⟨isIso_projectionFormulaMap_of_iso_right f E i,
    isIso_projectionFormulaMap_of_iso_right f E i.symm⟩

/-- Let `E ≅ E'`. If `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for `E`, then it is one
for `E'`. -/
theorem isIso_projectionFormulaMap_of_iso_left
    {E E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : E ≅ E')
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (h : IsIso (projectionFormulaMap f E K)) :
    IsIso (projectionFormulaMap f E' K) := by
  exact isIso_of_square (((derivedTensorProductFunctor Y.sheaf).mapIso
      ((derivedPushforward f).mapIso e)).app K)
    ((derivedPushforward f).mapIso (((derivedTensorProductFunctor X.sheaf).mapIso e).app
      ((derivedPullback f).obj K))) (projectionFormulaMap_natural_left f e.hom K)

/-- Invertibility of the projection-formula map depends on the source complex only through its
isomorphism class. -/
theorem isIso_projectionFormulaMap_congr_left
    {E E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : E ≅ E')
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    IsIso (projectionFormulaMap f E K) ↔ IsIso (projectionFormulaMap f E' K) :=
  ⟨isIso_projectionFormulaMap_of_iso_left f e K,
    isIso_projectionFormulaMap_of_iso_left f e.symm K⟩

/-! ### The structure sheaf in degree zero -/

/-- The structure sheaf of a ringed space in degree zero, as an object of the derived category. It
is reducible since it only abbreviates the image of the unit module under a functor. -/
abbrev singleUnit (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] :=
  (DerivedCategory.singleFunctor (Modules Z.sheaf) 0).obj
    (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf))

end DCAG.Cohomology.DerivedProjectionFormula

end
