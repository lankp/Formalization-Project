/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineDualizingUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedTensor
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
import Preliminaries.Tags.StacksAttribute

/-!
# Invertible objects under tensor functors, and the comparison of derived tensor products

A functor that carries tensor products to tensor products and the unit to the unit preserves
invertible objects. A derived tensor product on `D(R)` is a bifunctor whose value on K-flat
complexes is their total tensor product (`CochainComplex.DerivedTensor.DerivedTensorProductGeneral`,
[Stacks, Tag 0BYI]). Any two of them have isomorphic values on each pair of objects.

## Main definitions

* `DCAG.Duality.derivedTensorGeneralCompare`: the isomorphism between the values of any two
  derived tensor products of `R`-modules on a pair of objects.

## Main results

* `DCAG.Duality.isInvertible_obj_of_tensorIso`: a functor carrying tensor products and the
  unit to tensor products and the unit, objectwise, preserves invertible objects.

## References

* [Stacks, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.DerivedTensor Opposite

universe u

open scoped AlgebraicGeometry.StandardDerivedModuleCat

namespace DCAG.Duality

/-! ### Transport of invertibility along a functor -/

/-- An invertible object of a monoidal category stays invertible under a functor which carries
tensor products to tensor products and the unit to the unit, objectwise. -/
theorem isInvertible_obj_of_tensorIso {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D)
    (t : ∀ A B : C, F.obj (A ⊗ B) ≅ F.obj A ⊗ F.obj B) (e : F.obj (𝟙_ C) ≅ 𝟙_ D)
    {J : C} (hJ : MonoidalCategory.IsInvertible J) :
    MonoidalCategory.IsInvertible (F.obj J) := by
  obtain ⟨d⟩ := hJ
  exact ⟨{ inv := F.obj d.inv
           isoLeft := (t J d.inv).symm ≪≫ F.mapIso d.isoLeft ≪≫ e
           isoRight := (t d.inv J).symm ≪≫ F.mapIso d.isoRight ≪≫ e }⟩

/-! ### Comparing two derived tensor products of modules -/

/-- Any two derived tensor products of `R`-modules agree on a pair of objects: the
isomorphism between their values, through the total tensor complex of the chosen K-flat
resolutions of representatives of the two objects. -/
def derivedTensorGeneralCompare (A : Type u) [CommRing A]
    (T S : DerivedTensorProductGeneral.{u, u} A) (K L : TorAmplitudeTriangle.DerivedCat A) :
    (T.tensor.obj K).obj L ≅ (S.tensor.obj K).obj L := by
  let rK := CochainComplex.KFlat.chosenResolution.{u, u} (DerivedCategory.Q.objPreimage K)
  let rL := CochainComplex.KFlat.chosenResolution.{u, u} (DerivedCategory.Q.objPreimage L)
  haveI := rK.quasiIso
  haveI := rL.quasiIso
  let eK : DerivedCategory.Q.obj rK.complex ≅ K :=
    asIso (DerivedCategory.Q.map rK.π) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  let eL : DerivedCategory.Q.obj rL.complex ≅ L :=
    asIso (DerivedCategory.Q.map rL.π) ≪≫ DerivedCategory.Q.objObjPreimageIso L
  exact (T.tensor.mapIso eK.symm).app L ≪≫
    (T.tensor.obj (DerivedCategory.Q.obj rK.complex)).mapIso eL.symm ≪≫
    T.comparison rK.complex rL.complex rK.kFlat rL.kFlat ≪≫
    (S.comparison rK.complex rL.complex rK.kFlat rL.kFlat).symm ≪≫
    (S.tensor.mapIso eK).app (DerivedCategory.Q.obj rL.complex) ≪≫
    (S.tensor.obj K).mapIso eL

end DCAG.Duality
