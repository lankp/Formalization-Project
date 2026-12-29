/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/HomRestrictScalarsComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlatKInjectiveJoin
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelCriterion
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.Invertibility
public import Preliminaries.Categories.Adjunction.UniqueCompApp
import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarRestrictionTransport

/-!
# A component formula for the change-of-rings isomorphism of derived Hom

`DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso` — [stacks 0E1W] — is built from
four factors, and `DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso_hom_app` displays
them: the transported restriction comparison `τ`, the descended model comparison
`DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso`, the comparison of derived extension of
scalars with the scalar lift, and the inverse scalar-restriction comparison `δ`. This file
evaluates the model comparison by
`DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso_hom_app_of_iso` and the third factor by
`DCAG.DerivedHom.BaseChange.derivedExtensionScalarsLiftIso_inv_app`, so that every factor of the
resulting formula is a unit or counit of one of the four adjunctions in play, the
scalar-restriction comparison, or the representative model comparison
`DCAG.DerivedHom.BaseChange.derivedHomChangeOfRingsModelIso` at an explicit K-flat/K-injective
pair.

## Main results

* `DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso_inv_app` — **the inverse of the
  composite**, in the four named factors of
  `DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso_hom_app`.

## Implementation notes

`DCAG.DerivedHom.BaseChange.exists_kFlatKInjectiveJoin` produces the two representatives and the
K-injective resolution for any pair of objects, so the formulas apply at every component of the
isomorphism.

The statement repeats the `letI` instances and the `let` abbreviations of
`DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso_hom_app` verbatim, and binds the
third factor by an ascribed `let` to
`DCAG.DerivedHom.BaseChange.derivedExtensionScalarsLiftIso`, which is definitionally the local
`let` of that statement.

## References

* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0E1V](https://stacks.math.columbia.edu/tag/0E1V)
-/

section HomRestrictScalarsComponent

open CategoryTheory DCAG.DerivedHom

namespace DCAG.DerivedHom.BaseChange

universe uR uA uM

attribute [local instance] HasDerivedCategory.standard

/-- **The inverse component of [stacks 0E1W], in the four named factors.**

`DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso_hom_app` displays the component of
the change-of-rings isomorphism as a composite of four factors, each of them a component of an
isomorphism; this is the inverse of that composite, the four inverses in the opposite order.  The
transported restriction comparison `τ`, the model comparison `modelRestrictScalarsNatIso` and the
scalar-restriction comparison `δ` are simply read in the other direction, and the comparison `eF`
of the two derived extensions of scalars — the factor whose expansion into units and counits is
`DCAG.DerivedHom.BaseChange.derivedExtensionScalarsLiftIso_inv_app` — appears through its `hom`,
which `DCAG.DerivedHom.BaseChange.derivedExtensionScalarsLiftIso_hom_app` expands. -/
public theorem derivedHomRestrictScalarsNatIso_inv_app
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A) :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).Additive :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).left_adjoint_additive
    ∀ (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]
    (K : (DerivedCategory (ModuleCat.{max uR uA uM} R))ᵒᵖ)
    (M : DerivedCategory (ModuleCat.{max uR uA uM} A)),
    let a :=
      CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{uR, uA, uM}
        f F comparison
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR, max uR uA
      uM} R
    let S := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uA, max uR uA
      uM} A
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f'
      (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM}
        (ULift.{max uR uA uM} A)) ℤ)
    let a' := @CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction
      _ _ _ _ f' _ _ T.B T.alphaB T.isLeftDerivedB
    let δ : S.inverse ⋙ U ≅ V ⋙ E.inverse := scalarRestrictionIso.{uR, uA, uM} f
    let τ : U ⋙ E.functor ≅ S.functor ⋙ V :=
      Iso.compInverseIso (H := E.symm)
        ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫
          (Functor.associator _ _ _).symm)
    let eF : E.functor ⋙ T.B ≅ F ⋙ S.functor :=
      (E.toAdjunction.comp a').leftAdjointUniq ((a.comp S.toAdjunction).ofNatIsoRight δ)
    let HR := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} R)
    let HA := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} A)
    (derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F comparison).inv.app (K, M) =
      δ.hom.app (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)), S.functor.obj M)) ≫
        E.inverse.map (V.map (HA.map (CategoryTheory.Prod.mkHom (eF.hom.app K.unop).op
          (𝟙 (S.functor.obj M))))) ≫
        E.inverse.map ((modelRestrictScalarsNatIso f' T.B T.alphaB).inv.app
          (Opposite.op (E.functor.obj K.unop), S.functor.obj M)) ≫
        E.inverse.map (HR.map (CategoryTheory.Prod.mkHom (𝟙 (Opposite.op (E.functor.obj K.unop)))
          (τ.inv.app M))) := by
  intro _ _ _ _ F comparison _ K M
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

end DCAG.DerivedHom.BaseChange

end HomRestrictScalarsComponent
