/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/Monoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.DerivedVarieties.ExternalTensor.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import SchemeTheory.MorphismsOfSchemes.ResolutionsAndBounds.ExternalTensorFunctorial

/-!
# The external tensor product is monoidal

Let `X` and `Y` be schemes over `S`. The external tensor product `E ⊠ G` of an `O_X`-module `E`
and an `O_Y`-module `G` is the tensor product of their pullbacks to `X ×_S Y`. It carries the
pair of structure sheaves to the structure sheaf and tensor products to tensor products, so that
`(E ⊠ G) ⊗ (E' ⊠ G') ≅ (E ⊗ E') ⊠ (G ⊗ G')` and, by induction, the `n`-th tensor power of
`E ⊠ G` is `E^{⊗ n} ⊠ G^{⊗ n}`.

## Main definitions

* `AlgebraicGeometry.tensorSheafUnitLeft`, `AlgebraicGeometry.tensorSheafUnitRight`,
  `AlgebraicGeometry.tensorSheafAssoc`, `AlgebraicGeometry.tensorSheafInterchange`: the unitors,
  the associator and the interchange isomorphism of the tensor product of modules on a ringed
  space.
* `AlgebraicGeometry.tensorSheafMapIso`: a pair of isomorphisms of modules induces an
  isomorphism of tensor products.
* `AlgebraicGeometry.externalTensorProductTensorIso`: the external tensor product commutes with
  tensor products in each variable.

## Implementation notes

The tensor product is the native bifunctor `DCAG.SheafOfModules.Tensor.sheafTensor`.
The native monoidal structure `SheafOfModules.monoidalCategorySheafTensor` has that tensor
product on objects, so the unitors, associator, and braiding apply directly, without a comparison
between tensor representations. The monoidal structures are activated only locally.

`AlgebraicGeometry.tensorSheafNPow` is not `DCAG.tensorPower`: the latter is defined by
iterating the autoequivalence given by tensoring with an *invertible* module, so it exists only
for invertible modules, while the external tensor product has to be raised to a power for
arbitrary ones. Its zeroth power is the structure sheaf, which is what lets the induction for
`externalTensorProductNPowIso` run with no separate base case at `n = 1`.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace AlgebraicGeometry

section RingedSpace

open DCAG.SheafOfModules.TensorStalkRingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

attribute [local instance] presheafOfModulesMonoidal
  _root_.SheafOfModules.monoidalCategorySheafTensor
  _root_.SheafOfModules.symmetricCategorySheafTensor

/-- A pair of isomorphisms of modules on a ringed space induces an isomorphism of their tensor
products, namely the induced map on tensor products. -/
noncomputable def tensorSheafMapIso {F F' G G' : SheafOfModules.{u} (structureSheafRing X)}
    (e : F ≅ F') (e' : G ≅ G') :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (F)).obj (G)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (F')).obj (G')) :=
  (Functor.uncurry.obj
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).mapIso
      (X := (F, G)) (Y := (F', G')) (Iso.prod e e')

/-- The monoidal structure on modules over a ringed space whose tensor product is
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` and whose unit is the structure sheaf.
-/
noncomputable local instance ringedSpaceMonoidal :
    MonoidalCategory (SheafOfModules.{u} (structureSheafRing X)) :=
  _root_.SheafOfModules.monoidalCategorySheafTensor X.sheaf

/-- The monoidal structure `ringedSpaceMonoidal` on modules over a ringed space is braided. -/
noncomputable local instance ringedSpaceBraided :
    BraidedCategory (SheafOfModules.{u} (structureSheafRing X)) :=
  (_root_.SheafOfModules.symmetricCategorySheafTensor X.sheaf).toBraidedCategory

/-- The middle two factors of a fourfold tensor product of modules on a ringed space may be
exchanged. -/
noncomputable def tensorSheafInterchange
    (A B C D : SheafOfModules.{u} (structureSheafRing X)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (A)).obj
          (B))))).obj
        (((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (C)).obj
          (D))))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (A)).obj
          (C))))).obj
        (((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (B)).obj
          (D))))) :=
  α_ A B (C ⊗ D) ≪≫
    whiskerLeftIso A ((α_ B C D).symm ≪≫ whiskerRightIso (β_ B C) D ≪≫ α_ C B D) ≪≫
    (α_ A C (B ⊗ D)).symm

end RingedSpace

section Scheme

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The external tensor product commutes with tensor products: the tensor product of
`E ⊠ G` and `E' ⊠ G'` on `X ×_S Y` is `(E ⊗ E') ⊠ (G ⊗ G')`. -/
noncomputable def externalTensorProductTensorIso
    (E E' : X.Modules) (G G' : Y.Modules) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨(((pullback f g).toRingedSpace)).presheaf, (((pullback f g).toRingedSpace)).IsSheaf⟩).obj
        ((externalTensorProduct f g E G))).obj ((externalTensorProduct f g E' G'))) ≅
      externalTensorProduct f g
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (E)).obj (E')))
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (G)).obj (G'))) :=
  tensorSheafInterchange (pullback f g).toRingedSpace _ _ _ _ ≪≫
    tensorSheafMapIso (pullback f g).toRingedSpace
      (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (pullback.fst f g) E E').symm
      (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (pullback.snd f g) G G').symm

end Scheme

end AlgebraicGeometry
