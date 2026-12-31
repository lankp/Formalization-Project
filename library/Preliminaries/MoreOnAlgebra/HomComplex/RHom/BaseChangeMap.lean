/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/BaseChange/BaseChangeMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars

/-!
# The base change map of derived Hom

For a left derived functor `F` of extension of scalars along `R →+* A`: the map
`F(RHom_R(K, M)) ⟶ RHom_A(F K, F M)`.

## Main definitions

* `DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange`: the map.

## Main results

* `DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange_naturality`: it is natural.

## References

* [Stacks Project, Tag 0E1V](https://stacks.math.columbia.edu/tag/0E1V)
* [Stacks Project, Tag 0E1X](https://stacks.math.columbia.edu/tag/0E1X)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.DerivedExtensionScalars

universe uR uA uM

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedHom.BaseChange

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤ DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex (.up ℤ) ⋙
      DerivedCategory.Q)
  [F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (.up ℤ))]

/-- The components of `RHom_R(K, M|_R) ≅ RHom_A(F K, M)|_R`: the isomorphism for the lifts of the
two rings to a common universe, carried back along the lifts of scalars. -/
theorem derivedHomRestrictScalarsNatIso_hom_app
    (K : (DerivedCategory (ModuleCat.{max uR uA uM} R))ᵒᵖ)
    (M : DerivedCategory (ModuleCat.{max uR uA uM} A)) :
    let a := derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison
    let E := ScalarTransportedInternalHom.scalarEquivalence.{uR, max uR uA uM} R
    let S := ScalarTransportedInternalHom.scalarEquivalence.{uA, max uR uA uM} A
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f'
      (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM}
        (ULift.{max uR uA uM} A)) ℤ)
    let α' : DerivedCategory.Q ⋙ T.B ⟶
      (ModuleCat.extendScalars f').mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q := T.alphaB
    haveI : T.B.IsLeftDerivedFunctor α' (HomologicalComplex.quasiIso _ (.up ℤ)) := T.isLeftDerivedB
    let a' := derivedExtensionScalarsAdjunction f' T.B α'
    let δ : S.inverse ⋙ U ≅ V ⋙ E.inverse := scalarRestrictionIso.{uR, uA, uM} f
    let τ : U ⋙ E.functor ≅ S.functor ⋙ V :=
      Iso.compInverseIso (H := E.symm)
        ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫
          (Functor.associator _ _ _).symm)
    let eF : E.functor ⋙ T.B ≅ F ⋙ S.functor :=
      (E.toAdjunction.comp a').leftAdjointUniq ((a.comp S.toAdjunction).ofNatIsoRight δ)
    let HR := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} R)
    let HA := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} A)
    (derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F comparison).hom.app (K, M) =
      E.inverse.map (HR.map (Prod.mkHom (𝟙 (Opposite.op (E.functor.obj K.unop)))
          (τ.hom.app M))) ≫
        E.inverse.map ((modelRestrictScalarsNatIso f' T.B T.alphaB).hom.app
          (Opposite.op (E.functor.obj K.unop), S.functor.obj M)) ≫
        E.inverse.map (V.map (HA.map (Prod.mkHom (eF.inv.app K.unop).op
          (𝟙 (S.functor.obj M))))) ≫
        δ.inv.app (HA.obj (Opposite.op (S.functor.obj (F.obj K.unop)), S.functor.obj M)) :=
  rfl

end DCAG.DerivedHom.BaseChange

namespace DCAG.DerivedHom.ExtensionOfScalars

open BaseChange

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤ DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex (.up ℤ) ⋙
      DerivedCategory.Q)
  [F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (.up ℤ))]

/-- The map `RHom_R(K, M) ⟶ RHom_R(K, (F M)|_R) ≅ RHom_A(F K, F M)|_R` given by the unit at `M`. -/
def derivedHomBaseChangeMate :
    ScalarTransportedInternalHom.hom.{uR, max uR uA uM} R ⟶
      Functor.prod F.op F ⋙ ScalarTransportedInternalHom.hom.{uA, max uR uA uM} A ⋙
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory :=
  Functor.whiskerRight
      (NatTrans.prod (𝟙 (𝟭 (DerivedCategory (ModuleCat.{max uR uA uM} R))ᵒᵖ))
        (derivedExtensionScalarsAdjunction.{uR, uA, uM}
          f F comparison).unit)
      (ScalarTransportedInternalHom.hom.{uR, max uR uA uM} R) ≫
    Functor.whiskerLeft (Functor.prod (𝟭 _) F)
      (derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F comparison).hom

/-- The base change map `F(RHom_R(K, M)) ⟶ RHom_A(F K, F M)` for a left derived functor `F` of
extension of scalars: the transpose of `derivedHomBaseChangeMate`. -/
@[stacks 0E1V "the derived base-change map for derived hom", stacks 0E1X]
def derivedHomBaseChange
    (K M : DerivedCategory (ModuleCat.{max uR uA uM} R)) :
    F.obj ((ScalarTransportedInternalHom.hom.{uR, max uR uA uM} R).obj
      (Opposite.op K, M)) ⟶
      (ScalarTransportedInternalHom.hom.{uA, max uR uA uM} A).obj
        (Opposite.op (F.obj K), F.obj M) :=
  ((derivedExtensionScalarsAdjunction.{uR, uA, uM}
    f F comparison).homEquiv _ _).symm
    ((derivedHomBaseChangeMate.{uR, uA, uM} f F comparison).app (Opposite.op K, M))

/-- The transpose of the base change map. -/
theorem derivedHomBaseChange_homEquiv
    (K M : DerivedCategory (ModuleCat.{max uR uA uM} R)) :
    (derivedExtensionScalarsAdjunction.{uR, uA, uM}
        f F comparison).homEquiv _ _
        (derivedHomBaseChange.{uR, uA, uM} f F comparison K M) =
      (ScalarTransportedInternalHom.hom.{uR, max uR uA uM} R).map
          (𝟙 (Opposite.op K),
            (derivedExtensionScalarsAdjunction.{uR, uA, uM}
              f F comparison).unit.app M) ≫
        (derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F
          comparison).hom.app
          (Opposite.op K, F.obj M) :=
  Equiv.apply_symm_apply _ _

/-- The base change map is natural in both variables. -/
@[reassoc]
theorem derivedHomBaseChange_naturality
    {K K' M M' : DerivedCategory (ModuleCat.{max uR uA uM} R)}
    (k : K' ⟶ K) (m : M ⟶ M') :
    F.map ((ScalarTransportedInternalHom.hom.{uR, max uR uA uM} R).map
      (k.op, m)) ≫
        derivedHomBaseChange.{uR, uA, uM} f F comparison K' M' =
      derivedHomBaseChange.{uR, uA, uM} f F comparison K M ≫
        (ScalarTransportedInternalHom.hom.{uA, max uR uA uM} A).map ((F.map
          k).op, F.map m) :=
  (derivedExtensionScalarsAdjunction.{uR, uA, uM}
    f F comparison).homEquiv_naturality_right_square _ _ _ _
      ((derivedHomBaseChangeMate.{uR, uA, uM} f F comparison).naturality
        (Prod.mkHom k.op m))

end DCAG.DerivedHom.ExtensionOfScalars
