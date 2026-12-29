/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/ScalarRestrictionTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarRestrictionComponent

/-!
# Transporting the component formula for the scalar-restriction comparison

`DCAG.DerivedHom.BaseChange.scalarRestrictionIso_hom_app_Q` and
`DCAG.DerivedHom.BaseChange.scalarRestrictionIso_inv_app_Q` evaluate the scalar-restriction
comparison `δ` at the class `DerivedCategory.Q.obj X` of a cochain complex.  This file moves the
two formulas to an arbitrary object along an isomorphism to such a class, and computes the
components of the transported restriction comparison `τ` in terms of those of `δ`.

## Main results

* `DCAG.DerivedHom.BaseChange.scalarRestrictionTransportedIso_inv_app` — the same for the
  inverse components of `τ`.

## References

* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
-/

open CategoryTheory

namespace DCAG.DerivedHom.BaseChange

universe uR uA uM

attribute [local instance] HasDerivedCategory.standard

/-- The components of the transported restriction comparison `τ`, at abstract equivalences and an
abstract restriction comparison: the scalar unit, the comparison at the scalar lift, and the scalar
counit. -/
private theorem transportedIso_hom_app
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    (E : C ≌ C') (S : D ≌ D') (U : D ⥤ C) (V : D' ⥤ C')
    (δ : S.inverse ⋙ U ≅ V ⋙ E.inverse) (Y : D) :
    let τ : U ⋙ E.functor ≅ S.functor ⋙ V :=
      Iso.compInverseIso (H := E.symm)
        ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫
          (Functor.associator _ _ _).symm)
    τ.hom.app Y =
      E.functor.map (U.map (S.unitIso.hom.app Y) ≫ δ.hom.app (S.functor.obj Y)) ≫
        E.counitIso.hom.app (V.obj (S.functor.obj Y)) := by
  dsimp only
  simp [Iso.compInverseIso_hom_app, Iso.inverseCompIso_inv_app]

/-- The inverse components of the transported restriction comparison `τ`, at the same abstract
data: the scalar counit read backwards, then the comparison and the scalar unit read backwards
under the equivalence. -/
private theorem transportedIso_inv_app
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    (E : C ≌ C') (S : D ≌ D') (U : D ⥤ C) (V : D' ⥤ C')
    (δ : S.inverse ⋙ U ≅ V ⋙ E.inverse) (Y : D) :
    let τ : U ⋙ E.functor ≅ S.functor ⋙ V :=
      Iso.compInverseIso (H := E.symm)
        ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫
          (Functor.associator _ _ _).symm)
    τ.inv.app Y =
      E.counitIso.inv.app (V.obj (S.functor.obj Y)) ≫
        E.functor.map (δ.inv.app (S.functor.obj Y) ≫ U.map (S.unitIso.inv.app Y)) := by
  intro τ
  exact (Iso.inv_eq_inv (Iso.app τ Y)
      (E.functor.mapIso (U.mapIso (Iso.app S.unitIso Y) ≪≫ Iso.app δ (S.functor.obj Y)) ≪≫
        Iso.app E.counitIso (V.obj (S.functor.obj Y)))).2
    (transportedIso_hom_app E S U V δ Y)

/-- **The inverse components of the transported restriction comparison `τ`.**

The inverse component at `M` is the counit of the scalar lift over `R` read backwards, then the
component of `δ` and the unit of the scalar lift over `A`, both read backwards. -/
public theorem scalarRestrictionTransportedIso_inv_app
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    (M : DerivedCategory (ModuleCat.{max uR uA uM} A)) :
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM,uR,uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM,uR,uA} f).isLeftAdjoint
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
    τ.inv.app M =
      E.counitIso.inv.app (V.obj (S.functor.obj M)) ≫
        E.functor.map (δ.inv.app (S.functor.obj M) ≫ U.map (S.unitIso.inv.app M)) :=
  transportedIso_inv_app _ _ _ _ (scalarRestrictionIso.{uR, uA, uM} f) M

end DCAG.DerivedHom.BaseChange
