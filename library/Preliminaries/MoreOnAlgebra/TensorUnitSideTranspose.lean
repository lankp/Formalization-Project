/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorUnitSideTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorMateUnit
public import Preliminaries.MoreOnAlgebra.KFlatKInjectiveJoin
public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsComponent
public import Preliminaries.Categories.Equivalence.InverseMapTranspose
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.UnitTensorKFlatValue

/-!
# The unit of [stacks 0GMT] at a tensor product of K-flat complexes, transposed

## Main results

* `DCAG.DerivedHom.BaseChange.counitIso_inv_comp_functor_map_unit_tensor_eq_iff` -- the
  [stacks 0GMT] side equals a given morphism exactly when the
  transpose of that morphism is the value of the unit of [stacks 0GMT] at `W`.
* `DCAG.DerivedHom.BaseChange.inverse_map_comp_transportedIso_inv_comp_unitIso_inv` -- the
  transported restriction comparison `τ` transposes away: the transpose of anything followed by
  its inverse component is the transpose alone, followed by the inverse component of `δ` and the
  inverse unit of the scalar lift over `A`.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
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
/-- For a K-flat pair `K`, `L` and any morphism `rhs` out of the fixed-universe tensor product of
the two lifted classes, the [stacks 0GMT] side is `rhs` exactly when the transpose of `rhs` across
the scalar equivalence is the value of the unit of [stacks 0GMT] at `W = Q K ⊗ᴸ_R Q L`: the
canonical tensor comparison, then the degreewise unit of extension of scalars read through
`CategoryTheory.Functor.mapDerivedCategoryFactors` and back along the degreewise comparison of the
chosen model, then the restriction of `F` applied to the inverse tensor comparison. -/
theorem counitIso_inv_comp_functor_map_unit_tensor_eq_iff
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    letI : IsIso (comparison.app (tensorComplex.{uR, max uR uA uM} K L)) :=
      isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison
        (tensorComplex.{uR, max uR uA uM} K L)
        (kFlat_tensorComplex.{uR, max uA uM} K L hK hL)
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let W := (derivedHomAdjunctionOverRing.{uR, max uR uA uM,
      max uR uA uM + 1} R).tensor.obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)
    ∀ (rhs : (DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)).obj
          (E.functor.obj (DerivedCategory.Q.obj K),
            E.functor.obj (DerivedCategory.Q.obj L)) ⟶ E.functor.obj (U.obj (F.obj W))),
    (E.counitIso.inv.app ((DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)).obj
              (E.functor.obj (DerivedCategory.Q.obj K),
                E.functor.obj (DerivedCategory.Q.obj L))) ≫
          E.functor.map ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F
            comparison).unit.app W) =
        rhs) ↔
      E.inverse.map rhs ≫ E.unitIso.inv.app (U.obj (F.obj W)) =
        (derivedTensorComparison.{uR, max uR uA uM} R K L hL).hom ≫
          (DerivedCategory.Q.map
              (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
                (ComplexShape.up ℤ)).unit.app (tensorComplex.{uR, max uR uA uM} K L)) ≫
            (ModuleCat.restrictScalars.{max uR uA uM, uR,
                uA} f).mapDerivedCategoryFactors.inv.app
                (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj (tensorComplex.{uR, max uR uA uM} K L)) ≫
              (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
                (inv (comparison.app (tensorComplex.{uR, max uR uA uM} K L)))) ≫
          (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
            (F.map (derivedTensorComparison.{uR, max uR uA uM} R K L hL).inv) := by
  intro E U W rhs
  have : IsIso (comparison.app (tensorComplex.{uR, max uR uA uM} K L)) :=
    isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison
      (tensorComplex.{uR, max uR uA uM} K L)
      (kFlat_tensorComplex.{uR, max uA uM} K L hK hL)
  refine eq_comm.trans ((E.inverse_map_comp_unitIso_inv_eq_iff rhs
    ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app W)).symm.trans ?_)
  rw [derivedExtensionScalarsAdjunction_unit_app_tensor_kFlat.{uR, uA, uM} f F comparison
    K L hK hL]

/-- The transported restriction comparison, transposed away. -/
theorem inverse_map_comp_transportedIso_inv_comp_unitIso_inv
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    (M : DerivedCategory (ModuleCat.{max uR uA uM} A)) :
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let S := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uA,
      max uR uA uM} A
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let δ : S.inverse ⋙ U ≅ V ⋙ E.inverse := scalarRestrictionIso.{uR, uA, uM} f
    let τ : U ⋙ E.functor ≅ S.functor ⋙ V :=
      Iso.compInverseIso (H := E.symm)
        ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫
          (Functor.associator _ _ _).symm)
    ∀ {Z : DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))}
      (x : Z ⟶ V.obj (S.functor.obj M)),
    E.inverse.map (x ≫ τ.inv.app M) ≫ E.unitIso.inv.app (U.obj M) =
      E.inverse.map x ≫ δ.inv.app (S.functor.obj M) ≫ U.map (S.unitIso.inv.app M) := by
  intro f' E S U V δ τ Z x
  rw [E.inverse.map_comp, Category.assoc]
  exact congrArg (fun z ↦ E.inverse.map x ≫ z)
    ((E.inverse_map_comp_unitIso_inv_eq_iff (τ.inv.app M)
      (δ.inv.app (S.functor.obj M) ≫ U.map (S.unitIso.inv.app M))).mpr
        (scalarRestrictionTransportedIso_inv_app.{uR, uA, uM} f M))

end DCAG.DerivedHom.BaseChange
