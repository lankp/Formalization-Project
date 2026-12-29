/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ShiftedDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZeroUnconditional
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
import Preliminaries.Tags.StacksAttribute

/-!
# The degree-`c` cohomology of a derived tensor product with a shifted module

`DCAG.DerivedTensor.RingedSite.degreeZeroTensorIso` identifies `H^0(A[0] ⊗^L_O G[0])` with
`A ⊗_O G`, unconditionally. This file identifies

`H^c(K ⊗^L_O G[0]⟦-c⟧)`,

the degree-`c` cohomology of a derived tensor product whose right factor is a module placed in
degree `c`, with the degree-zero cohomology of the unshifted product, as the composite of two
standard isomorphisms:

* the right factor can be shifted out of the tensor product, because `K ⊗^L_O -` commutes with
  the shift — that is the field `DerivedTensorProduct.commShift_right`;
* `H^c` of a `(-c)`-shift is `H^0`, by the shift sequence on the homology functors of a derived
  category.

Neither step needs flatness or K-flatness, so the composite inherits the unconditionality of
`degreeZeroTensorIso`.

## Main definitions

* `DCAG.HomologyShift.homologyShiftIso`: `H^i(-⟦n⟧) ≅ H^{n+i}(-)` on the derived category of
  an arbitrary abelian category.
* `DCAG.DerivedTensor.RingedSite.tensorSingleToSingle`: **the canonical map
  `A[0] ⊗^L_O F[0] ⟶ (A ⊗_O F)[0]`**, again with no flatness and no K-flatness. Unlike the
  isomorphisms above this is only a map: away from degree zero its source has the Tor sheaves
  of `A` and `F` as cohomology.

## Main results

* `DCAG.DerivedTensor.RingedSite.homologyMap_tensorSingleToSingle`: in degree zero
  `tensorSingleToSingle` *is* `degreeZeroTensorMap`.

## Implementation notes

`DCAG.HomologyShift.homologyShiftIso` is stated for an arbitrary abelian category with a
derived category rather than for `Modules R`; it is the Mathlib instance
`(homologyFunctor C 0).ShiftSequence ℤ` read at a fixed pair of degrees.

The shift index is a general `n` in `tensorShiftRightIso` and is specialised to `-c` only in
`homologyShiftedTensorIso`, where the degree `c` and the shift `-c` cancel.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v' u' u d

namespace DCAG.HomologyShift

/-- **`H^i` of an `n`-shift is `H^{n+i}`.** The shift sequence on the homology functors of a
derived category, read as a natural isomorphism at a fixed pair of degrees. -/
def homologyShiftIso (C : Type u') [Category.{v'} C] [Abelian C] [HasDerivedCategory.{w} C]
    (n i j : ℤ) (h : n + i = j) :
    shiftFunctor (DerivedCategory C) n ⋙ DerivedCategory.homologyFunctor C i ≅
      DerivedCategory.homologyFunctor C j :=
  (DerivedCategory.homologyFunctor C 0).shiftIso n i j h

end DCAG.HomologyShift

namespace DCAG.DerivedTensor.RingedSite

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Modules R)]
variable
  [(DCAG.SheafOfModules.Tensor.sheafTensor R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

/-! ### The derived tensor product of two modules, compared with their ordinary one -/

/-- **The canonical map `A[0] ⊗^L_O F[0] ⟶ (A ⊗_O F)[0]`**, with no flatness and no K-flatness
hypothesis on either factor.

Unlike `degreeZeroTensorMap`, which compares the two in degree zero only and is invertible
there (`isIso_degreeZeroTensorMap`), this is a map of complexes and is *not* invertible in
general: its lower cohomology sheaves are the Tor sheaves of `A` and `F`.

It is the field `DerivedTensorProduct.toTensor` at the two single complexes, followed by
`totSingleIsoSingle`, which identifies the total tensor complex of two modules in degree zero
with their tensor product in degree zero. -/
def tensorSingleToSingle (A F : Modules R) :
    ((derivedTensorProductFunctor R).obj (DerivedCategory.Q.obj (sg R A))).obj
        (DerivedCategory.Q.obj (sg R F)) ⟶
      DerivedCategory.Q.obj (sg R (((DCAG.SheafOfModules.Tensor.sheafTensor R).obj A).obj F)) :=
  (canonicalDerivedTensorProduct R).toTensor (sg R A) (sg R F) ≫
    DerivedCategory.Q.map (totSingleIsoSingle R F A).hom

/-- **In degree zero the canonical map `A[0] ⊗^L_O F[0] ⟶ (A ⊗_O F)[0]` is the degree-zero
comparison:** on `H^0`, followed by the identification `H^0((A ⊗_O F)[0]) ≅ A ⊗_O F`, it is
`degreeZeroTensorMap`. -/
theorem homologyMap_tensorSingleToSingle (A F : Modules R) :
    (DerivedCategory.homologyFunctor (Modules R) 0).map (tensorSingleToSingle R A F) ≫
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso (Modules R) 0).app
          (((DCAG.SheafOfModules.Tensor.sheafTensor R).obj A).obj F)).hom =
      degreeZeroTensorMap R F A := by
  rw [tensorSingleToSingle, Functor.map_comp, Category.assoc, degreeZeroTensorMap,
    totSingleHomologyIso_hom]

/-! ### The canonical map in the termwise model of the total tensor complex -/

section TermwiseModel

open CategoryTheory.MonoidalCategory

/-- The monoidal structure on `Mod(O)` whose tensor product is
`DCAG.SheafOfModules.Tensor.sheafTensor`. `Mod(O)` also carries a localized monoidal structure;
only this one has `sheafTensor` as its `MonoidalCategory.curriedTensor`. -/
local instance monoidalModules : MonoidalCategory (Modules R) :=
  SheafOfModules.monoidalCategorySheafTensor R

/-- The tensor product of `monoidalModules` is additive in each variable on morphisms. -/
local instance monoidalPreadditiveModules : MonoidalPreadditive (Modules R) :=
  SheafOfModules.monoidalPreadditiveSheafTensor R

end TermwiseModel

end DCAG.DerivedTensor.RingedSite

end
