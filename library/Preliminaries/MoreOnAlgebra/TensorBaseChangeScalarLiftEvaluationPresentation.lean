/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/
TensorBaseChangeScalarLiftEvaluationPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsTransposeSplit
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeScalarLiftEvaluation

/-!
# The transposed inverse of [stacks 0E1W]: existence of the split presentation

## Main results

* `Dualizing.exists_scalarLiftEvaluationPresentation` -- the split presentation
  `Dualizing.tensorBaseChangeMor_eq_iff_scalarLiftEvaluation` asks for exists at every K-flat
  pair.
* `Dualizing.tensorBaseChangeMor_eq_iff_exists_scalarLiftEvaluation` -- the [stacks 068I]
  identification at a K-flat pair holds exactly when there is such a presentation whose
  no-transpose equation holds.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory DCAG.DerivedHom
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars
open CochainComplex.ExtendScalars

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace Dualizing

attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

include hF in
/-- The split presentation of the transposed inverse of [stacks 0E1W] exists at a K-flat pair. -/
theorem exists_scalarLiftEvaluationPresentation
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    let X₃ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
            ((CochainComplex.DerivedTensor.extensionOfScalarsCochain.{uR, uA,
              max uR uA uM} f).obj (CochainComplex.DerivedTensor.tensorComplex.{uR,
                max uR uA uM} K L))
    ∀ (J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ)
      (I : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ℤ)
      [J.IsKInjective] [I.IsKInjective]
      (q : (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
        f').obj J ⟶ I) [QuasiIso q]
      (n : X₃ ⟶ J) [QuasiIso n],
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let dR := derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R
    let dA := derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A
    let W := dR.tensor.obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)
    let HR := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} R)
    let TR := DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)
    ∃ (P P' L' M' : DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)))
      (v : E.functor.obj (U.obj (dA.hom.obj
        (Opposite.op (F.obj (DerivedCategory.Q.obj L)), F.obj W))) ⟶ P)
      (p : P ⟶ P') (lam : E.functor.obj (DerivedCategory.Q.obj L) ⟶ L')
      (rho : M' ⟶ E.functor.obj (U.obj (F.obj W))) (c : TR.obj (P', L') ⟶ M'),
      dR.homEquiv (U.obj (dA.hom.obj
            (Opposite.op (F.obj (DerivedCategory.Q.obj L)), F.obj W)))
          (DerivedCategory.Q.obj L) (U.obj (F.obj W))
          ((_root_.DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA,
            uM} f F comparison).inv.app
              (Opposite.op (DerivedCategory.Q.obj L), F.obj W)) =
        E.inverse.map
            (TR.map
                ((v, 𝟙 (E.functor.obj (DerivedCategory.Q.obj L))) :
                  ((E.functor.obj (U.obj (dA.hom.obj
                        (Opposite.op (F.obj (DerivedCategory.Q.obj L)), F.obj W))),
                      E.functor.obj (DerivedCategory.Q.obj L)) :
                    DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                      DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
                    (P, E.functor.obj (DerivedCategory.Q.obj L))) ≫
              DerivedInternalHom.Model.homEquiv P
                (E.functor.obj (DerivedCategory.Q.obj L))
                (E.functor.obj (U.obj (F.obj W)))
                (p ≫ (DerivedInternalHom.Model.homEquiv P' L' M').symm c ≫
                  HR.map ((lam.op, rho) :
                    ((Opposite.op L', M') :
                      (DerivedCategory (ModuleCat.{max uR uA uM}
                        (ULift.{max uR uA uM} R)))ᵒᵖ ×
                        DerivedCategory (ModuleCat.{max uR uA uM}
                          (ULift.{max uR uA uM} R))) ⟶
                      (Opposite.op (E.functor.obj (DerivedCategory.Q.obj L)),
                        E.functor.obj (U.obj (F.obj W)))))) ≫
          E.unitIso.inv.app (U.obj (F.obj W)) := by
  intro f' X₃ J I hJ hI q hq n hn E U dR dA W HR TR
  open _root_.DCAG.DerivedHom.BaseChange
    _root_.DCAG.DerivedHom.ScalarTransportedInternalHom in
  exact ⟨_, _, _, _, _, _, _, _, _,
    homEquiv_derivedHomRestrictScalarsNatIso_inv_app_tensorKFlat_split.{uR, uA, uM}
      f F comparison K L hK hL J I q n _ _
      (derivedScalarEquivalence_symm_counit_app.{uR, max uR uA uM, max uR uA uM + 1} R _)
      (derivedScalarEquivalence_counit_app.{uR, max uR uA uM, max uR uA uM + 1} R _)⟩

include hF in
/-- At a pair of K-flat complexes, `Dualizing.tensorBaseChangeMor` is the structure map of derived
base change if and only if an equation holds for some presentation of the inverse of [stacks 0E1W].
-/
theorem tensorBaseChangeMor_eq_iff_exists_scalarLiftEvaluation
    (D : TotalDerivedExtensionScalars.{uR, max uR uA uM, uA, max uR uA uM + 1,
      max uR uA uM + 1} f)
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let dR := derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R
    let dA := derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A
    let W := dR.tensor.obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)
    let HR := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} R)
    let TR := DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)
    (tensorBaseChangeMor.{uR, uA, uM} f F comparison D (DerivedCategory.Q.obj K)
            (DerivedCategory.Q.obj L) =
          derivedTensorBaseChange.{uR, uA, uM} f F comparison (DerivedCategory.Q.obj K)
            (DerivedCategory.Q.obj L) ↔
        ∃ (P P' L' M' : DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)))
          (v : E.functor.obj (U.obj (dA.hom.obj
            (Opposite.op (F.obj (DerivedCategory.Q.obj L)), F.obj W))) ⟶ P)
          (p : P ⟶ P') (lam : E.functor.obj (DerivedCategory.Q.obj L) ⟶ L')
          (rho : M' ⟶ E.functor.obj (U.obj (F.obj W))) (c : TR.obj (P', L') ⟶ M'),
          (dR.homEquiv (U.obj (dA.hom.obj
                  (Opposite.op (F.obj (DerivedCategory.Q.obj L)), F.obj W)))
                (DerivedCategory.Q.obj L) (U.obj (F.obj W))
                ((_root_.DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA,
                  uM} f F comparison).inv.app
                    (Opposite.op (DerivedCategory.Q.obj L), F.obj W)) =
              E.inverse.map
                  (TR.map
                      ((v, 𝟙 (E.functor.obj (DerivedCategory.Q.obj L))) :
                        ((E.functor.obj (U.obj (dA.hom.obj
                              (Opposite.op (F.obj (DerivedCategory.Q.obj L)), F.obj W))),
                            E.functor.obj (DerivedCategory.Q.obj L)) :
                          DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                            DerivedCategory (ModuleCat.{max uR uA uM}
                              (ULift.{max uR uA uM} R))) ⟶
                          (P, E.functor.obj (DerivedCategory.Q.obj L))) ≫
                    DerivedInternalHom.Model.homEquiv P
                      (E.functor.obj (DerivedCategory.Q.obj L))
                      (E.functor.obj (U.obj (F.obj W)))
                      (p ≫ (DerivedInternalHom.Model.homEquiv P' L' M').symm c ≫
                        HR.map ((lam.op, rho) :
                          ((Opposite.op L', M') :
                            (DerivedCategory (ModuleCat.{max uR uA uM}
                              (ULift.{max uR uA uM} R)))ᵒᵖ ×
                              DerivedCategory (ModuleCat.{max uR uA uM}
                                (ULift.{max uR uA uM} R))) ⟶
                              (Opposite.op (E.functor.obj (DerivedCategory.Q.obj L)),
                                E.functor.obj (U.obj (F.obj W)))))) ≫
                E.unitIso.inv.app (U.obj (F.obj W))) ∧
            TR.map ((E.functor.map ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F
                      comparison).unit.app (DerivedCategory.Q.obj K) ≫
                      U.map ((dA.homEquiv (F.obj (DerivedCategory.Q.obj K))
                        (F.obj (DerivedCategory.Q.obj L)) (F.obj W)).symm
                        (tensorBaseChangeMor.{uR, uA, uM} f F comparison D
                          (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)))) ≫ v ≫ p, lam) :
                  ((E.functor.obj (DerivedCategory.Q.obj K),
                      E.functor.obj (DerivedCategory.Q.obj L)) :
                    DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                      DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
                    (P', L')) ≫ c ≫ rho =
              E.counitIso.inv.app (TR.obj (E.functor.obj (DerivedCategory.Q.obj K),
                  E.functor.obj (DerivedCategory.Q.obj L))) ≫
                E.functor.map ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F
                  comparison).unit.app W)) := by
  intro E U dR dA W HR TR
  have key := tensorBaseChangeMor_eq_iff_scalarLiftEvaluation.{uR, uA, uM} f F comparison D
    (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
  refine ⟨fun heq ↦ ?_, fun ⟨_, _, _, _, _, _, _, _, _, hb, hev⟩ ↦
    (key _ _ _ _ _ _ _ _ _ hb).mpr hev⟩
  obtain ⟨J, n, hn, hJ⟩ := CochainComplex.exists_quasiIso_isKInjective
    (((ModuleCat.restrictScalars.{max uR uA uM}
      (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
          (tensorComplex.{uR, max uR uA uM} K L)))
  obtain ⟨I, q, hq, hI⟩ := CochainComplex.exists_quasiIso_isKInjective
    ((CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
      (((ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom :
        ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A))).obj J)
  obtain ⟨P, P', L', M', v, p, lam, rho, c, hb⟩ :=
    exists_scalarLiftEvaluationPresentation.{uR, uA, uM} f F comparison K L hK hL J I q n
  exact ⟨P, P', L', M', v, p, lam, rho, c, hb, (key _ _ _ _ _ _ _ _ _ hb).mp heq⟩

end Dualizing
