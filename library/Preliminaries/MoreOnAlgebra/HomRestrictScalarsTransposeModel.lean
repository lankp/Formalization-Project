/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/HomRestrictScalarsTransposeModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsTranspose
public import Preliminaries.MoreOnAlgebra.TensorCovariantKFlatLiftInverse

/-!
# The uncurried inverse component of [stacks 0E1W] with its one content factor passed in

`DCAG.DerivedHom.BaseChange.homEquiv_derivedHomRestrictScalarsNatIso_inv_app` values the
[stacks 0A63] transpose `ψ` of the inverse component of [stacks 0E1W] in six factors.  Five are
transport — two counits of the scalar equivalence, the scalar equivalence of the scalar-restriction
comparison `δ`, the comparison `eF` of the two derived extensions of scalars, and the transported
restriction comparison `τ` — and one carries the mathematics: the inverse component of the
descended comparison `DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso` at the scalar lift
of the ring map.

`…_of_counit_values` already takes the two counits as hypotheses rather than substituting them,
because neither of them sits at a class and a consumer may hold several presentations of its
argument.  The content factor is in the same position for the same reason: its value depends on a
K-flat presentation of the contravariant variable and a K-injective presentation of the covariant
one, and at the keystone's pair those are
`DCAG.DerivedHom.BaseChange.scalarLiftQObjIso` and
`DCAG.DerivedHom.BaseChange.tensorKFlatKInjectiveLift`, while another consumer may hold others.

So this file widens the hypothesis list by one: `ψ`'s value holds with whatever a consumer can
prove the content factor to be.  As with the counits the value is passed as a local variable, which
`subst` eliminates with no matching — the composite being far past the size at which `rw` fails on
two sides that print identically, the implicit instance arguments of
`CategoryTheory.Functor.mapDerivedCategoryFactors` being elaborated in different files and agreeing
only at default transparency.

The value to pass at the keystone's pair is
`DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso_inv_app_tensorKFlat_changeOfRingsMap`, in
which the factor is the canonical chain-level map
`DCAG.DerivedHom.BaseChange.homComplexChangeOfRingsMap` of [stacks 0E1W] and nothing else.

**What is not done here.**  No tag is registered and no caveat is lifted.  Both hypotheses of
`Dualizing.tensorComparisonCompatibility_of_tensorBaseChangeMor` remain open: this is the
substitution hook for one factor of the identification `hmu`, and it says nothing about the
comparison identity `h`, whose frontier is
`Dualizing.tensorComparisonCompatibility_of_kFlat_tail`.

## Main results

* `DCAG.DerivedHom.BaseChange.homEquiv_derivedHomRestrictScalarsNatIso_inv_app_of_model_value`
  — the uncurried inverse component with the two counits **and** the descended comparison's
  inverse component all passed in.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
-/

@[expose] public section

open CategoryTheory DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace DCAG.DerivedHom.BaseChange

/-- **The uncurried inverse component of [stacks 0E1W] with its two counits and its one content
factor passed in.**

`DCAG.DerivedHom.BaseChange.homEquiv_derivedHomRestrictScalarsNatIso_inv_app_of_counit_values`
with a third hypothesis: the inverse component of the descended comparison
`DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso` at the scalar lift `f'`, read at the
contravariant object `E (K.unop)` and the covariant object `S M`, is also taken as a value rather
than written out.  That factor is the only one of the six carrying mathematics, every other being
a unit, a counit or a localization comparison, and its value depends on presentations of the two
variables that the consumer chooses.

At the keystone's pair the value to pass is
`DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso_inv_app_tensorKFlat_changeOfRingsMap`,
whose only non-transport factor is the chain-level map of [stacks 0E1W]. -/
public theorem homEquiv_derivedHomRestrictScalarsNatIso_inv_app_of_model_value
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
    ∀ (c₁ : E.functor.obj (E.inverse.obj (V.obj (HA.obj
            (Opposite.op (S.functor.obj (F.obj K.unop)), S.functor.obj M)))) ⟶
          V.obj (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)), S.functor.obj M)))
    (c₂ : E.inverse.obj (E.functor.obj (U.obj M)) ⟶ U.obj M)
    (m : V.obj (HA.obj (Opposite.op (T.B.obj (E.functor.obj K.unop)), S.functor.obj M)) ⟶
      HR.obj (Opposite.op (E.functor.obj K.unop), V.obj (S.functor.obj M)))
    (_hc₁ : (derivedScalarEquivalence.{uR, max uR uA uM,
          max uR uA uM + 1} R).symm.toAdjunction.counit.app
        (V.obj (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)), S.functor.obj M))) = c₁)
    (_hc₂ : (derivedScalarEquivalence.{uR, max uR uA uM,
          max uR uA uM + 1} R).toAdjunction.counit.app (U.obj M) = c₂)
    (_hm : (modelRestrictScalarsNatIso f' T.B T.alphaB).inv.app
        (Opposite.op (E.functor.obj K.unop), S.functor.obj M) = m),
    (derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).homEquiv
        (U.obj (S.inverse.obj (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)),
          S.functor.obj M))))
        K.unop (U.obj M)
        ((derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F comparison).inv.app (K, M)) =
      E.inverse.map
          ((DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)).map
              ((E.functor.map (δ.hom.app (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)),
                      S.functor.obj M))) ≫
                  c₁,
                𝟙 (E.functor.obj K.unop)) :
                  ((E.functor.obj (U.obj (S.inverse.obj (HA.obj
                        (Opposite.op (S.functor.obj (F.obj K.unop)), S.functor.obj M)))),
                      E.functor.obj K.unop) :
                    DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                      DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
                    (V.obj (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)),
                        S.functor.obj M)),
                      E.functor.obj K.unop)) ≫
            DerivedInternalHom.Model.homEquiv
              (V.obj (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)), S.functor.obj M)))
              (E.functor.obj K.unop) (E.functor.obj (U.obj M))
              (V.map (HA.map (CategoryTheory.Prod.mkHom (eF.hom.app K.unop).op
                  (𝟙 (S.functor.obj M)))) ≫
                m ≫
                  HR.map (CategoryTheory.Prod.mkHom (𝟙 (Opposite.op (E.functor.obj K.unop)))
                    (τ.inv.app M)))) ≫
        c₂ := by
  intro F comparison hF K M a E S f' U V T a' δ τ eF HR HA c₁ c₂ m hc₁ hc₂ hm
  have := hF
  subst hc₁ hc₂ hm
  exact homEquiv_derivedHomRestrictScalarsNatIso_inv_app.{uR, uA, uM} f F comparison K M

end DCAG.DerivedHom.BaseChange

end
