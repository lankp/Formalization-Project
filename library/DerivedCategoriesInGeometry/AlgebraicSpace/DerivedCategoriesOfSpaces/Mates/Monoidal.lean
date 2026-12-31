/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs

/-!
# Lemma 2.13, monoidal: `D(𝒪_X)` and `D_qc(X)` are symmetric monoidal categories under `⊗^L`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), **Lemma
2.13** (`lem:spacey_Lipman_Hashimoto`): "For each `X ∈ Sp`, set `X^* = X_* = D_qc(X)`, which is a
closed `Δ`-category with product `⊗` and internal Hom `𝐑𝓗om(E, -)`."  This file describes the
symmetric monoidal structures defined in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal/Defs.lean` from AxiomMath's
Stacks 0FPT: product, unit and the monoidal inclusion `D_qc(X) ⥤ D(𝒪_X)`.

## Main results

For an algebraic space `X` (no hypothesis), with the structures defined in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal/Defs.lean`:

* `monoidalD X : MonoidalCategory (D(𝒪_X))` and `symmetricD X`: AxiomMath's monoidal structure of
  Stacks 0FPT on the derived category of modules of the small étale ringed site of `X`
  (`DCAG.SheafOfModules.DerivedTensorProduct.monoidal`: the derived category of K-flat
  complexes, re-seated so that the tensor product is the derived tensor product on the nose),
  with the symmetry induced by the Koszul symmetry of complexes
  (`DerivedMonoidalGeneral.derivedSymmetric`, re-seated by AxiomMath's `reseatSymmetric`).
  By definition (`curriedTensor_monoidalD`, `tensorObj_monoidalD`, `tensorUnit_monoidalD`): the
  tensor product is `⊗^L` (`AlgebraicSpace.tensor`, Stacks 06YU) and the unit is `𝒪_X` in degree
  zero (`IntegralTransform.structureObj`).  Associativity, unit and symmetry constraints with the
  pentagon, triangle and hexagon identities are part of Mathlib's `MonoidalCategory`,
  `SymmetricCategory`.
* `Dqc_isMonoidal`: `D_qc(X) ⊆ D(𝒪_X)` contains the unit (`IntegralTransform.Dqc_structureObj`) and
  is closed under `⊗^L` (Stacks 08F5,
  `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`).
* `monoidalDqc X`, `symmetricDqc X`: the induced symmetric monoidal structure on
  `D_qc(X)` (Mathlib's monoidal full subcategory), with `E ⊗ F = E ⊗^L F`
  (`tensorObj_monoidalDqc`, `tensorObj_monoidalDqc_eq_tensorQc`) and unit `𝒪_X`
  (`tensorUnit_monoidalDqc`); the inclusion `D_qc(X) ⥤ D(𝒪_X)` is monoidal (`ιMonoidalDqc`).

The structures are definitions, not global instances (as in AxiomMath: `D(𝒪_X)` carries more
than one monoidal structure with isomorphic tensor products).

## Implementation notes

The monoidal structure of `D_qc(X)` uses AxiomMath's
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor` (Stacks 08F5).

### Non-vacuity

The structures are data on categories that exist for every algebraic space;
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor` is the
statement of an AxiomMath theorem.

## References

* [GL26] Lemma 2.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 06YU, 08F5, 0FPT, 0FPU.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Mates

open DCAG.AlgebraicSpace

open DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (X : AlgebraicSpaces B S hS)

/-- The tensor product of `monoidalD X` is `⊗^L`, as an equality of bifunctors. -/
theorem curriedTensor_monoidalD :
    @curriedTensor (D B S hS X) _ (monoidalD X) = AlgebraicSpace.tensor X := rfl

/-- The unit of `monoidalD X` is `𝒪_X` in degree zero. -/
theorem tensorUnit_monoidalD :
    @MonoidalCategoryStruct.tensorUnit (D B S hS X) _ (monoidalD X).toMonoidalCategoryStruct =
      structureObj X := rfl

/-- The tensor product of two objects for `monoidalD X` is `E ⊗^L F`. -/
theorem tensorObj_monoidalD (E F : D B S hS X) :
    @MonoidalCategoryStruct.tensorObj (D B S hS X) _ (monoidalD X).toMonoidalCategoryStruct E F =
      ((AlgebraicSpace.tensor X).obj E).obj F := rfl

variable {X} in
/-- The morphism `g ⊗ E` for `monoidalD X` is `g ⊗^L E`. -/
theorem whiskerRight_monoidalD {K L : D B S hS X} (g : K ⟶ L) (E : D B S hS X) :
    letI := monoidalD X
    g ▷ E = ((AlgebraicSpace.tensor X).map g).app E :=
  rfl

/-! ### `D_qc(X)` -/

variable {X} in
/-- The morphism `g ⊗ E` for `monoidalDqc X` is, in `D(𝒪_X)`, the morphism `g ⊗^L E`. -/
theorem whiskerRight_monoidalDqc_hom {K L : (Dqc X).FullSubcategory} (g : K ⟶ L)
    (E : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    (g ▷ E).hom = ((AlgebraicSpace.tensor X).map g.hom).app E.obj :=
  rfl

/-- The tensor product of `monoidalDqc` is `⊗^L`. -/
theorem tensorObj_monoidalDqc (E F : (Dqc X).FullSubcategory) :
    (@MonoidalCategoryStruct.tensorObj (Dqc X).FullSubcategory _
      (monoidalDqc X).toMonoidalCategoryStruct E F).obj =
      ((AlgebraicSpace.tensor X).obj E.obj).obj F.obj := rfl

/-- The tensor product of `monoidalDqc` is the functor `tensorQc`
(`AlgebraicSpace/DerivedCategoriesOfSpaces/DqcFunctors/Defs.lean`). -/
theorem tensorObj_monoidalDqc_eq_tensorQc (E F : (Dqc X).FullSubcategory) :
    @MonoidalCategoryStruct.tensorObj (Dqc X).FullSubcategory _
      (monoidalDqc X).toMonoidalCategoryStruct E F = (tensorQc E).obj F := rfl

/-- The unit of `monoidalDqc` is `𝒪_X`. -/
theorem tensorUnit_monoidalDqc :
    (@MonoidalCategoryStruct.tensorUnit (Dqc X).FullSubcategory _
      (monoidalDqc X).toMonoidalCategoryStruct).obj = structureObj X := rfl

/-- The inclusion `D_qc(X) ⥤ D(𝒪_X)` is a monoidal functor. -/
@[instance_reducible]
def ιMonoidalDqc :
    @Functor.Monoidal _ _ (monoidalDqc X) _ _ (monoidalD X) (Dqc X).ι :=
  letI := monoidalD X
  haveI := Dqc_isMonoidal X
  inferInstance

end DCAG.Mates
