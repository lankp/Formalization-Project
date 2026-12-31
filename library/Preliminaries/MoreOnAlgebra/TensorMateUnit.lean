/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorMateUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorMateFormula

/-!
# The lax monoidal structure map of derived base change, characterized by the unit

Let `F : D(R) ⥤ D(A)` be a model of derived extension of scalars along `R → A` and
`μ : F X ⊗ᴸ_A F Y ⟶ F (X ⊗ᴸ_R Y)` its lax monoidal structure map,
`Dualizing.derivedTensorBaseChange`. It is the only morphism whose double transpose is the transpose
of the unit of [stacks 0GMT], followed by the isomorphism of [stacks 0E1W].

## Main results

* `Dualizing.unit_comp_homEquiv_symm_derivedTensorBaseChange` — the characterization: the
  double transpose of `μ` is the transpose of the unit of [stacks 0GMT], followed by the
  change-of-rings isomorphism of [stacks 0E1W].
* `Dualizing.eq_derivedTensorBaseChange_of_unit` — it *is* a characterization: a morphism
  satisfying that equation is `μ`.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0E1X](https://stacks.math.columbia.edu/tag/0E1X)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace Dualizing

attribute [local instance] extendScalarsAdditiveOfRingHom

/-- The transpose of `F.map a ≫ b` under an adjunction is `a` followed by the transpose of `b`. -/
private theorem unit_comp_map_map_comp {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {X Y : C} {Z : D} (a : X ⟶ Y) (b : F.obj Y ⟶ Z) :
    adj.unit.app X ≫ G.map (F.map a ≫ b) = a ≫ adj.unit.app Y ≫ G.map b := by
  rw [G.map_comp, ← Category.assoc]
  exact (congrArg (· ≫ G.map b) (adj.unit_naturality a)).trans (Category.assoc _ _ _)

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

/-- The lax monoidal structure map of derived base change, characterized by the unit `X ⟶ (F X)|_R`
of derived extension of scalars and the isomorphism `RHom_A(F Y, M)|_R ≅ RHom_R(Y, M|_R)`, without
the base-change map of derived Hom. -/
theorem unit_comp_homEquiv_symm_derivedTensorBaseChange
    (X Y : DerivedCategory (ModuleCat.{max uR uA uM} R)) :
    (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app X ≫
        (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.map
          (((derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).homEquiv (F.obj
              X) (F.obj Y)
              (F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1}
                  R).tensor.obj (X, Y)))).symm
            (derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y)) =
      ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).homEquiv X Y
            ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj (F.obj
                ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj
                    (X, Y))))).symm
          ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
              ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj (X,
                  Y))) ≫
        (DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F
            comparison).hom.app
          (Opposite.op Y, F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1}
              R).tensor.obj (X, Y))) := by
  have hmu : (((derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).homEquiv
      (F.obj X) (F.obj Y)
        (F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj
            (X, Y)))).symm
      (derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y)) =
      F.map ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensorHomUnit X
          Y) ≫
        DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{uR, uA, uM} f F comparison Y
            ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj (X,
                Y)) := by
    rw [derivedTensorBaseChange_eq.{uR, uA, uM} f F comparison X Y]
    exact AddEquiv.symm_apply_apply ..
  have hbch := ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).homEquiv_unit
    _ _ _).symm.trans
      (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange_homEquiv.{uR, uA, uM} f F
        comparison Y ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1}
          R).tensor.obj (X, Y)))
  refine (congrArg (fun z ↦ _ ≫ (ModuleCat.restrictScalars.{max uR uA uM}
    f).mapDerivedCategory.map z) hmu).trans ((unit_comp_map_map_comp _ _ _).trans
      ((congrArg (_ ≫ ·) hbch).trans ((Category.assoc _ _ _).symm.trans ?_)))
  exact congrArg (· ≫ _) (DerivedHomAdjunction.tensorHomUnit_comp_hom_map
    (derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R) X Y _ _)

/-- The characterization of `Dualizing.derivedTensorBaseChange` is a characterization. A
morphism `F X ⊗ᴸ_A F Y ⟶ F (X ⊗ᴸ_R Y)` satisfying the equation of
`Dualizing.unit_comp_homEquiv_symm_derivedTensorBaseChange` is the lax monoidal structure map of
derived base change.  Both transposes involved are bijections, so there is exactly one such
morphism. -/
theorem eq_derivedTensorBaseChange_of_unit
    (X Y : DerivedCategory (ModuleCat.{max uR uA uM} R))
    (g : (derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).tensor.obj (F.obj X,
        F.obj Y) ⟶ F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1}
            R).tensor.obj (X, Y)))
    (hg : (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app X ≫
        (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.map
          (((derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).homEquiv (F.obj
              X) (F.obj Y)
              (F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1}
                  R).tensor.obj (X, Y)))).symm g) =
      ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).homEquiv X Y
            ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj (F.obj
                ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj
                    (X, Y))))).symm
          ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
              ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj (X,
                  Y))) ≫
        (DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F
            comparison).hom.app
          (Opposite.op Y, F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1}
              R).tensor.obj (X, Y)))) :
    g = derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y := by
  refine ((derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).homEquiv (F.obj X)
      (F.obj Y)
    (F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj (X,
        Y)))).symm.injective ?_
  refine ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).homEquiv X
    ((derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).hom.obj
      (Opposite.op (F.obj Y),
        F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM,
          max uR uA uM + 1} R).tensor.obj (X, Y))))).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hg,
    unit_comp_homEquiv_symm_derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y]

end Dualizing
