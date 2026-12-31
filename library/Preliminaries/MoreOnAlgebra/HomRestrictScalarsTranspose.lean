/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/HomRestrictScalarsTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorMateFormula
public import Preliminaries.MoreOnAlgebra.KFlatKInjectiveJoin
public import Preliminaries.Categories.Adjunction.UniqueCompApp
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Transport
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsComponent

/-!
# The transposed inverse of [stacks 0E1W]

The transpose, under the adjunction of [stacks 0A63], of a component of the inverse of the
isomorphism of [stacks 0E1W] is computed over the lifted rings.

## Main results

* `DCAG.DerivedHom.BaseChange.homEquiv_derivedHomRestrictScalarsNatIso_inv_app_of_eq` — the
  cancellation: given any presentation of the inverse component as a morphism `w` followed by
  the scalar equivalence applied to a morphism `x` of the `ULift` world, its [stacks 0A63]
  transpose over `R` is the fixed-universe transpose of `x` alone, precomposed with the
  fixed-universe tensor of `w` read through one counit, and postcomposed with the other counit.
* `DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso_inv_app_comp` — the presentation:
  the last three of the four factors of
  `DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso_inv_app` are all images of the
  scalar equivalence, so they merge into one.
* `DCAG.DerivedHom.BaseChange.homEquiv_derivedHomRestrictScalarsNatIso_inv_app` — the
  uncurried inverse component, valued: the two together.  Two counits of the scalar
  equivalence, the scalar equivalence of the scalar-restriction comparison, and one
  fixed-universe transpose.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
-/

@[expose] public section

open CategoryTheory DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace DCAG.DerivedHom.BaseChange

/-- The uncurried inverse component of [stacks 0E1W].

Suppose the inverse component of the change-of-rings isomorphism at `(K, M)` is presented as a
morphism `w` into the scalar equivalence of an object `Z` of the `ULift` world, followed by that
equivalence applied to a morphism `x` of it.  Then the [stacks 0A63] transpose of the component
over `R` is the *fixed-universe* transpose of `x`, precomposed with the fixed-universe tensor of
`w` read through the counit of the one adjunction of the scalar equivalence and postcomposed with
the counit of the other. -/
theorem homEquiv_derivedHomRestrictScalarsNatIso_inv_app_of_eq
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
    (M : DerivedCategory (ModuleCat.{max uR uA uM} A))
    (Z : DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)))
    (w : (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj
        ((_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{uA, max uR uA uM} A).obj
          (Opposite.op (F.obj K.unop), M)) ⟶
      (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
        max uR uA uM} R).inverse.obj Z)
    (x : Z ⟶ (DerivedInternalHom.Model.hom (ULift.{max uR uA uM} R)).obj
      (Opposite.op ((_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
          max uR uA uM} R).functor.obj K.unop),
        (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
            max uR uA uM} R).functor.obj
          ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj M))),
    (derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F comparison).inv.app (K, M) =
        w ≫ (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
          max uR uA uM} R).inverse.map x →
      (derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).homEquiv
          ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj
            ((_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{uA, max uR uA uM} A).obj
              (Opposite.op (F.obj K.unop), M)))
          K.unop
          ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj M)
          ((derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F comparison).inv.app (K, M)) =
        (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
              max uR uA uM} R).inverse.map
            ((DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)).map
                (((_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
                        max uR uA uM} R).functor.map w ≫
                    (derivedScalarEquivalence.{uR, max uR uA uM,
                      max uR uA uM + 1} R).symm.toAdjunction.counit.app Z,
                  𝟙 ((_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
                    max uR uA uM} R).functor.obj K.unop)) :
                  (((_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
                          max uR uA uM} R).functor.obj
                        ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj
                          ((_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{uA,
                            max uR uA uM} A).obj (Opposite.op (F.obj K.unop), M))),
                      (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
                        max uR uA uM} R).functor.obj K.unop) :
                    DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                      DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
                    (Z,
                      (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
                        max uR uA uM} R).functor.obj K.unop)) ≫
              DerivedInternalHom.Model.homEquiv Z
                ((_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
                  max uR uA uM} R).functor.obj K.unop)
                ((_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
                    max uR uA uM} R).functor.obj
                  ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj M)) x) ≫
          (derivedScalarEquivalence.{uR, max uR uA uM, max uR uA uM + 1} R).toAdjunction.counit.app
            ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj M) := by
  intro F comparison hF K M Z w x h
  rw [h]
  exact DCAG.DerivedHom.DerivedHomAdjunction.transportHomEquiv_comp_functor_map
    (derivedHomAdjunctionULift.{uR, max uR uA uM, max uR uA uM + 1} (R := R)).toDerivedHomAdjunction
    (derivedScalarEquivalence.{uR, max uR uA uM, max uR uA uM + 1} R) _ K.unop _ Z w x

/-- The inverse component of [stacks 0E1W] as one morphism followed by the scalar
equivalence. The inverse component is the component of the scalar-restriction comparison `δ`
followed by the image under the scalar equivalence of the `ULift` world of a single morphism, the
composite of the last three of the four factors of
`DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso_inv_app`. -/
theorem derivedHomRestrictScalarsNatIso_inv_app_comp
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
        E.inverse.map
          (V.map (HA.map (CategoryTheory.Prod.mkHom (eF.hom.app K.unop).op
              (𝟙 (S.functor.obj M)))) ≫
            (modelRestrictScalarsNatIso f' T.B T.alphaB).inv.app
                (Opposite.op (E.functor.obj K.unop), S.functor.obj M) ≫
              HR.map (CategoryTheory.Prod.mkHom (𝟙 (Opposite.op (E.functor.obj K.unop)))
                (τ.inv.app M))) := by
  intro F comparison hF K M a E S f' U V T a' δ τ eF HR HA
  rw [derivedHomRestrictScalarsNatIso_inv_app.{uR, uA, uM} f F comparison K M,
    ← Functor.map_comp, ← Functor.map_comp]

/-- The transpose, by [stacks 0A63], of the inverse component of [stacks 0E1W] is the composite of
two counits of the scalar equivalence, the image of the comparison `δ` and one transpose over the
lifted rings. -/
theorem homEquiv_derivedHomRestrictScalarsNatIso_inv_app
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
    (derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).homEquiv
        (U.obj (S.inverse.obj (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)),
          S.functor.obj M))))
        K.unop (U.obj M)
        ((derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F comparison).inv.app (K, M)) =
      E.inverse.map
          ((DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)).map
              ((E.functor.map (δ.hom.app (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)),
                      S.functor.obj M))) ≫
                  (derivedScalarEquivalence.{uR, max uR uA uM,
                      max uR uA uM + 1} R).symm.toAdjunction.counit.app
                    (V.obj (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)),
                      S.functor.obj M))),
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
                (modelRestrictScalarsNatIso f' T.B T.alphaB).inv.app
                    (Opposite.op (E.functor.obj K.unop), S.functor.obj M) ≫
                  HR.map (CategoryTheory.Prod.mkHom (𝟙 (Opposite.op (E.functor.obj K.unop)))
                    (τ.inv.app M)))) ≫
        (derivedScalarEquivalence.{uR, max uR uA uM,
          max uR uA uM + 1} R).toAdjunction.counit.app (U.obj M) := by
  intro F comparison hF K M a E S f' U V T a' δ τ eF HR HA
  exact homEquiv_derivedHomRestrictScalarsNatIso_inv_app_of_eq.{uR, uA, uM} f F comparison K M
    (V.obj (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)), S.functor.obj M)))
    (δ.hom.app (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)), S.functor.obj M)))
    (V.map (HA.map (CategoryTheory.Prod.mkHom (eF.hom.app K.unop).op
        (𝟙 (S.functor.obj M)))) ≫
      (modelRestrictScalarsNatIso f' T.B T.alphaB).inv.app
          (Opposite.op (E.functor.obj K.unop), S.functor.obj M) ≫
        HR.map (CategoryTheory.Prod.mkHom (𝟙 (Opposite.op (E.functor.obj K.unop)))
          (τ.inv.app M)))
    (derivedHomRestrictScalarsNatIso_inv_app_comp.{uR, uA, uM} f F comparison K M)

end DCAG.DerivedHom.BaseChange
