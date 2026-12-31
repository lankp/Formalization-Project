/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeScalarLiftEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Basic
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeBridge
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeScalarLiftTranspose

/-!
# The structure map of derived base change by an equation without transposes

Let `F : D(R) ⥤ D(A)` be derived extension of scalars.  The lax monoidal structure map is
`F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)`; `Dualizing.tensorBaseChangeMor` is the candidate of [stacks 068I] for it.

## Main results

* `Dualizing.eq_derivedTensorBaseChange_iff_scalarLiftEvaluation` -- a morphism is the lax
  monoidal structure map of derived base change exactly when an equation of morphisms out of
  `E X ⊗ᴸ E Y` holds, with no transpose on either side.
* `Dualizing.tensorBaseChangeMor_eq_iff_scalarLiftEvaluation` -- the same for
  `Dualizing.tensorBaseChangeMor`.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars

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
/-- A morphism is the lax monoidal structure map of derived base change exactly when an equation
of morphisms out of `E X ⊗ᴸ E Y` holds. -/
theorem eq_derivedTensorBaseChange_iff_scalarLiftEvaluation
    (X Y : DerivedCategory (ModuleCat.{max uR uA uM} R)) :
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let dR := derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R
    let dA := derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A
    let W := dR.tensor.obj (X, Y)
    let HR := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} R)
    let TR := DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)
    ∀ (g : dA.tensor.obj (F.obj X, F.obj Y) ⟶ F.obj W)
      (P P' L' M' : DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)))
      (v : E.functor.obj (U.obj (dA.hom.obj (Opposite.op (F.obj Y), F.obj W))) ⟶ P)
      (p : P ⟶ P') (lam : E.functor.obj Y ⟶ L')
      (rho : M' ⟶ E.functor.obj (U.obj (F.obj W))) (c : TR.obj (P', L') ⟶ M')
      (_hb : dR.homEquiv (U.obj (dA.hom.obj (Opposite.op (F.obj Y), F.obj W))) Y
            (U.obj (F.obj W))
            ((_root_.DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA,
              uM} f F comparison).inv.app (Opposite.op Y, F.obj W)) =
          E.inverse.map
              (TR.map
                  ((v, 𝟙 (E.functor.obj Y)) :
                    ((E.functor.obj (U.obj (dA.hom.obj (Opposite.op (F.obj Y), F.obj W))),
                        E.functor.obj Y) :
                      DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                        DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
                      (P, E.functor.obj Y)) ≫
                DerivedInternalHom.Model.homEquiv P (E.functor.obj Y)
                  (E.functor.obj (U.obj (F.obj W)))
                  (p ≫ (DerivedInternalHom.Model.homEquiv P' L' M').symm c ≫
                    HR.map ((lam.op, rho) :
                      ((Opposite.op L', M') :
                        (DerivedCategory (ModuleCat.{max uR uA uM}
                          (ULift.{max uR uA uM} R)))ᵒᵖ ×
                          DerivedCategory (ModuleCat.{max uR uA uM}
                            (ULift.{max uR uA uM} R))) ⟶
                        (Opposite.op (E.functor.obj Y),
                          E.functor.obj (U.obj (F.obj W)))))) ≫
            E.unitIso.inv.app (U.obj (F.obj W))),
    g = derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y ↔
      TR.map ((E.functor.map ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F
                comparison).unit.app X ≫
                U.map ((dA.homEquiv (F.obj X) (F.obj Y) (F.obj W)).symm g)) ≫ v ≫ p, lam) :
            ((E.functor.obj X, E.functor.obj Y) :
              DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
              (P', L')) ≫ c ≫ rho =
        E.counitIso.inv.app (TR.obj (E.functor.obj X, E.functor.obj Y)) ≫
          E.functor.map ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F
            comparison).unit.app W) := by
  intro E U dR dA W HR TR g P P' L' M' v p lam rho c hb
  refine (eq_derivedTensorBaseChange_iff_scalarLiftTranspose.{uR, uA, uM} f F comparison X Y g
    P v _ hb).trans ?_
  conv_lhs => rw [← Category.assoc, ← Category.assoc, Category.assoc _ v p]
  exact (DerivedInternalHom.Model.adjunction
    (ULift.{max uR uA uM} R)).toDerivedHomAdjunction.comp_homEquiv_symm_comp_hom_map_eq_iff _
      lam rho c _

include hF in
/-- `Dualizing.tensorBaseChangeMor` is the lax monoidal structure map if and only if an equation of
morphisms out of `E X ⊗ᴸ E Y` without transposes holds. -/
theorem tensorBaseChangeMor_eq_iff_scalarLiftEvaluation
    (D : TotalDerivedExtensionScalars.{uR, max uR uA uM, uA, max uR uA uM + 1,
      max uR uA uM + 1} f)
    (X Y : DerivedCategory (ModuleCat.{max uR uA uM} R)) :
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let dR := derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R
    let dA := derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A
    let W := dR.tensor.obj (X, Y)
    let HR := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} R)
    let TR := DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)
    ∀ (P P' L' M' : DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)))
      (v : E.functor.obj (U.obj (dA.hom.obj (Opposite.op (F.obj Y), F.obj W))) ⟶ P)
      (p : P ⟶ P') (lam : E.functor.obj Y ⟶ L')
      (rho : M' ⟶ E.functor.obj (U.obj (F.obj W))) (c : TR.obj (P', L') ⟶ M')
      (_hb : dR.homEquiv (U.obj (dA.hom.obj (Opposite.op (F.obj Y), F.obj W))) Y
            (U.obj (F.obj W))
            ((_root_.DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA,
              uM} f F comparison).inv.app (Opposite.op Y, F.obj W)) =
          E.inverse.map
              (TR.map
                  ((v, 𝟙 (E.functor.obj Y)) :
                    ((E.functor.obj (U.obj (dA.hom.obj (Opposite.op (F.obj Y), F.obj W))),
                        E.functor.obj Y) :
                      DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                        DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
                      (P, E.functor.obj Y)) ≫
                DerivedInternalHom.Model.homEquiv P (E.functor.obj Y)
                  (E.functor.obj (U.obj (F.obj W)))
                  (p ≫ (DerivedInternalHom.Model.homEquiv P' L' M').symm c ≫
                    HR.map ((lam.op, rho) :
                      ((Opposite.op L', M') :
                        (DerivedCategory (ModuleCat.{max uR uA uM}
                          (ULift.{max uR uA uM} R)))ᵒᵖ ×
                          DerivedCategory (ModuleCat.{max uR uA uM}
                            (ULift.{max uR uA uM} R))) ⟶
                        (Opposite.op (E.functor.obj Y),
                          E.functor.obj (U.obj (F.obj W)))))) ≫
            E.unitIso.inv.app (U.obj (F.obj W))),
    tensorBaseChangeMor.{uR, uA, uM} f F comparison D X Y =
          derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y ↔
      TR.map ((E.functor.map ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F
                comparison).unit.app X ≫
                U.map ((dA.homEquiv (F.obj X) (F.obj Y) (F.obj W)).symm
                  (tensorBaseChangeMor.{uR, uA, uM} f F comparison D X Y))) ≫ v ≫ p, lam) :
            ((E.functor.obj X, E.functor.obj Y) :
              DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
              (P', L')) ≫ c ≫ rho =
        E.counitIso.inv.app (TR.obj (E.functor.obj X, E.functor.obj Y)) ≫
          E.functor.map ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F
            comparison).unit.app W) := by
  intro E U dR dA W HR TR P P' L' M' v p lam rho c hb
  exact eq_derivedTensorBaseChange_iff_scalarLiftEvaluation.{uR, uA, uM} f F comparison X Y
    (tensorBaseChangeMor.{uR, uA, uM} f F comparison D X Y) P P' L' M' v p lam rho c hb

end Dualizing
