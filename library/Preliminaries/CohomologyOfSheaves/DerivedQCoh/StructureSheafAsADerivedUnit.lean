/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/StructureSheafAsADerivedUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightUnitorNaturality
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaUnit
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The structure sheaf as unit of the derived tensor product

Let `f : X ⟶ Y` be a morphism of ringed spaces. The structure sheaf in degree zero is the unit of
the derived tensor product, and `Lf^*(O_Y[0]) ≅ O_X[0]`.

## Main definitions

* `DCAG.RingedSpace.derivedTensorLeftUnitIso` and `DCAG.RingedSpace.derivedTensorRightUnitorNatIso`:
  the unit constraints of the derived tensor product.
* `DCAG.RingedSpace.derivedPullbackSingleUnitIso`: the derived pullback of the structure sheaf.

## Main results

* `DCAG.RingedSpace.derivedTensorRightUnitor_naturality`: naturality of the right unit constraint.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite

open scoped CategoryTheory.Prod

universe u

namespace DCAG.RingedSpace

attribute [local instance] HasDerivedCategory.standard

/-- Stated here because instance search does not find it below a quantifier over modules. -/
local instance instWEqualsLocallyBijectiveOpens (X : TopCat.{u}) :
    (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

variable (Z : RingedSpace.{u, u})

/-- `O_Z[0] ⊗^L A ≅ A` for every object `A` of `D(O_Z)`. -/
def derivedTensorLeftUnitIso
    (A : DerivedCategory (_root_.SheafOfModules.{u} (structureSheafRing Z))) :
    ((derivedTensorProductFunctor Z.sheaf).obj
          ((DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing Z)) 0).obj
            (_root_.SheafOfModules.unit
              (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)))).obj A ≅ A :=
  DerivedTensorProduct.leftUnitIso Z.toRingedSite (canonicalDerivedTensorProduct Z.sheaf) A

/-- The natural isomorphism `- ⊗^L O_Z[0] ≅ 𝟭 D(O_Z)`. -/
def derivedTensorRightUnitorNatIso :
    (derivedTensorProductFunctor Z.sheaf).flip.obj
        ((DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing Z)) 0).obj
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf))) ≅
      𝟭 (DerivedCategory (_root_.SheafOfModules.{u} (structureSheafRing Z))) :=
  DerivedTensorProduct.rightUnitorNatIso Z.toRingedSite (canonicalDerivedTensorProduct Z.sheaf)

/-- The isomorphism `- ⊗^L O_Z[0] ≅ 𝟭 D(O_Z)` is natural, stated for the derived tensor product as a
functor of two variables. -/
theorem derivedTensorRightUnitor_naturality
    {W W' : DerivedCategory (_root_.SheafOfModules.{u} (structureSheafRing Z))} (u : W ⟶ W') :
    (Functor.uncurry.obj (derivedTensorProductFunctor Z.sheaf)).map
          ((u ×ₘ 𝟙 ((DerivedCategory.singleFunctor
                (_root_.SheafOfModules.{u} (structureSheafRing Z)) 0).obj
              (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)))) :
            ((W, (DerivedCategory.singleFunctor
                  (_root_.SheafOfModules.{u} (structureSheafRing Z)) 0).obj
                (_root_.SheafOfModules.unit
                  (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf))) : _ × _) ⟶
              (W', (DerivedCategory.singleFunctor
                    (_root_.SheafOfModules.{u} (structureSheafRing Z)) 0).obj
                  (_root_.SheafOfModules.unit
                    (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)))) ≫
        ((derivedTensorRightUnitorNatIso Z).app W').hom =
      ((derivedTensorRightUnitorNatIso Z).app W).hom ≫ u :=
  DerivedTensorProduct.rightUnitorNatIso_naturality_uncurry Z.toRingedSite
    (canonicalDerivedTensorProduct Z.sheaf) u

/-- **[Stacks, Tag 0FPT], the unit constraint on the left, for a ringed space, as a natural
isomorphism**: `𝒪_Z[0] ⊗^𝐋_{𝒪_Z} - ≅ 𝟭 D(𝒪_Z)`.

This is `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitNatIso` ([Stacks, Tag
0FPT]) for the
canonical derived tensor product, read at the ringed site of the space.  Unlike the situation
on the right, no comparison of two isomorphisms is involved: its value at an object is
`derivedTensorLeftUnitIso` itself, by `derivedTensorLeftUnitorNatIso_app`. -/
def derivedTensorLeftUnitorNatIso :
    (derivedTensorProductFunctor Z.sheaf).obj
        ((DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing Z)) 0).obj
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf))) ≅
      𝟭 (DerivedCategory (_root_.SheafOfModules.{u} (structureSheafRing Z))) :=
  DerivedTensorProduct.leftUnitNatIso Z.toRingedSite (canonicalDerivedTensorProduct Z.sheaf)

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The derived pullback of the structure sheaf: `Lf^*(O_Y[0]) ≅ O_X[0]`. -/
def derivedPullbackSingleUnitIso :
    (derivedPullback f).obj
        ((DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing Y)) 0).obj
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf))) ≅
      (DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing X)) 0).obj
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) :=
  DCAG.Cohomology.derivedPullbackSingleIso f
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf))
      (DCAG.SheafOfModules.isFlat_unit Y.sheaf) ≪≫
    (DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (structureSheafRing X)) 0).mapIso
      (DCAG.RingedSpace.pullbackObjUnitIso f)

end DCAG.RingedSpace

end
