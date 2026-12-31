/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeScalarLiftTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorBaseChangeBridge
public import Preliminaries.MoreOnAlgebra.KFlatKInjectiveJoin
public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsTranspose
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Basic
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeScalarLift

/-!
# The structure map of derived base change by an equation of transposes

Let `F : D(R) ⥤ D(A)` be derived extension of scalars.  The lax monoidal structure map is
`F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)`; `Dualizing.tensorBaseChangeMor` is the candidate of [stacks 068I] for it.

## Main results

* `Dualizing.eq_derivedTensorBaseChange_iff_scalarLiftTranspose` -- a morphism is the lax monoidal
  structure map of derived base change exactly when a composite of three morphisms of `D(ULift R)`
  equals the fixed-universe transpose of the unit side.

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
/-- A morphism is the lax monoidal structure map of derived base change exactly when a composite
of three morphisms of the scalar-lift world equals the transpose of the unit side. -/
theorem eq_derivedTensorBaseChange_iff_scalarLiftTranspose
    (X Y : DerivedCategory (ModuleCat.{max uR uA uM} R)) :
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let dR := derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R
    let dA := derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A
    let W := dR.tensor.obj (X, Y)
    let HR := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} R)
    ∀ (g : dA.tensor.obj (F.obj X, F.obj Y) ⟶ F.obj W)
      (P : DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)))
      (v : E.functor.obj (U.obj (dA.hom.obj (Opposite.op (F.obj Y), F.obj W))) ⟶ P)
      (a : P ⟶ HR.obj (Opposite.op (E.functor.obj Y), E.functor.obj (U.obj (F.obj W))))
      (_hb : dR.homEquiv (U.obj (dA.hom.obj (Opposite.op (F.obj Y), F.obj W))) Y
            (U.obj (F.obj W))
            ((_root_.DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA,
              uM} f F comparison).inv.app (Opposite.op Y, F.obj W)) =
          E.inverse.map
              ((DerivedInternalHom.Model.tensor (ULift.{max uR uA uM} R)).map
                  ((v, 𝟙 (E.functor.obj Y)) :
                    ((E.functor.obj (U.obj (dA.hom.obj (Opposite.op (F.obj Y), F.obj W))),
                        E.functor.obj Y) :
                      DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                        DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
                      (P, E.functor.obj Y)) ≫
                DerivedInternalHom.Model.homEquiv P (E.functor.obj Y)
                  (E.functor.obj (U.obj (F.obj W))) a) ≫
            E.unitIso.inv.app (U.obj (F.obj W))),
    g = derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y ↔
      E.functor.map ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app X ≫
              U.map ((dA.homEquiv (F.obj X) (F.obj Y) (F.obj W)).symm g)) ≫
            v ≫ a =
        (DerivedInternalHom.Model.homEquiv (E.functor.obj X) (E.functor.obj Y)
            (E.functor.obj (U.obj (F.obj W)))).symm
          (E.counitIso.inv.app ((DerivedInternalHom.Model.tensor
                (ULift.{max uR uA uM} R)).obj (E.functor.obj X, E.functor.obj Y)) ≫
            E.functor.map ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F
              comparison).unit.app W)) := by
  intro E U dR dA W HR g P v a hb
  refine (eq_derivedTensorBaseChange_iff_scalarLift.{uR, uA, uM} f F comparison X Y g _ hb).trans
    ?_
  exact (DerivedInternalHom.Model.adjunction
    (ULift.{max uR uA uM} R)).toDerivedHomAdjunction.tensor_map_id_comp_homEquiv_eq_iff _ v a _

end Dualizing
