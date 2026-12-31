/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/UnitTensorKFlatValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorCovariantKFlatLift
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsResolution

/-!
# The unit of [stacks 0GMT] at a derived tensor product of K-flat classes

The unit of [stacks 0GMT] at `Q K ⊗ᴸ_R Q L`, for K-flat complexes `K` and `L`, is computed by the
termwise unit at `K ⊗_R L`.

## Main results

* `DCAG.DerivedHom.BaseChange.derivedExtensionScalarsAdjunction_unit_app_tensor_kFlat` -- the
  unit of [stacks 0GMT] at `Q K ⊗ᴸ_R Q L` for a K-flat pair: the canonical tensor comparison,
  then the degreewise unit of the extension--restriction adjunction on cochain complexes read
  through `CategoryTheory.Functor.mapDerivedCategoryFactors` and back along the model comparison,
  then the restriction of `F` applied to the inverse comparison.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor DCAG.DerivedHom
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace DCAG.DerivedHom.BaseChange

attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

include hF in
/-- The unit of [stacks 0GMT] at a derived tensor product of K-flat classes.

For K-flat complexes `K` and `L`, the unit of [stacks 0GMT] at the derived tensor product
`Q K ⊗ᴸ_R Q L` of [stacks 0A63] is the canonical tensor comparison
`CochainComplex.DerivedTensor.derivedTensorComparison`, then the degreewise unit of the
extension--restriction adjunction on cochain complexes read through
`CategoryTheory.Functor.mapDerivedCategoryFactors` and back along the model comparison, then the
restriction of `F` applied to the inverse tensor comparison. -/
theorem derivedExtensionScalarsAdjunction_unit_app_tensor_kFlat
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    letI : IsIso (comparison.app (tensorComplex.{uR, max uR uA uM} K L)) :=
      isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison
        (tensorComplex.{uR, max uR uA uM} K L)
        (kFlat_tensorComplex.{uR, max uA uM} K L hK hL)
    (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
        ((DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
            max uR uA uM + 1} R).tensor.obj
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) =
      (derivedTensorComparison.{uR, max uR uA uM} R K L hL).hom ≫
        (DerivedCategory.Q.map
            (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).unit.app (tensorComplex.{uR, max uR uA uM} K L)) ≫
          (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.app
              (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj (tensorComplex.{uR, max uR uA uM} K L)) ≫
            (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
              (inv (comparison.app (tensorComplex.{uR, max uR uA uM} K L)))) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
          (F.map (derivedTensorComparison.{uR, max uR uA uM} R K L hL).inv) :=
  derivedExtensionScalarsAdjunction_unit_app_eq_of_model.{uR, uA, uM} f F comparison
    ((DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
        max uR uA uM + 1} R).tensor.obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L))
    (tensorComplex.{uR, max uR uA uM} K L) (kFlat_tensorComplex.{uR, max uA uM} K L hK hL)
    (derivedTensorComparison.{uR, max uR uA uM} R K L hL)

end DCAG.DerivedHom.BaseChange
