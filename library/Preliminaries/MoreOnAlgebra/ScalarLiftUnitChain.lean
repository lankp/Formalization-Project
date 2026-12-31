/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/ScalarLiftUnitChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsTransportClass
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport

/-!
# The scalar lift of the degreewise unit of extension of scalars

The unit of the scalar equivalence of [stacks 0E1W] and the scalar lift of the unit of extension of
scalars are computed at the class of a cochain complex: both come from chain maps.

## Main results

* `DCAG.DerivedHom.BaseChange.scalarEquivalence_unitIso_hom_app_Q_comp` -- the unit of the
  scalar equivalence at a class, followed by the scalar-lift presentation read backwards, is a
  localized chain map.
* `DCAG.DerivedHom.BaseChange.scalarLiftExtendUnitChain` -- the chain map the scalar lift of the
  degreewise unit of extension of scalars collapses to.
* `DCAG.DerivedHom.BaseChange.exists_scalarLiftExtendComparison` -- that chain map is a
  transpose.

## References

* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor
open DCAG.DerivedHom.ScalarTransportedInternalHom

namespace DCAG.DerivedHom.BaseChange

attribute [local instance] HasDerivedCategory.standard

universe u v uR uA uM

section Unit

/-- The inverse counit of the equivalence of complexes that the scalar lift localizes. -/
def scalarLiftCounitInv (B : Type u) [CommRing B]
    (Y : CochainComplex (ModuleCat.{max u v} B) ℤ) :
    Y ⟶ ((ModuleCat.restrictScalars.{max u v}
        (ULift.ringEquiv : ULift.{v} B ≃+* B).symm.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
      (((ModuleCat.restrictScalars.{max u v}
          (ULift.ringEquiv : ULift.{v} B ≃+* B).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Y) :=
  (uliftComplexEquivalence.{u, v} B).counitIso.inv.app Y

/-- If `a ≫ b` and `b ≫ c` are identities, then `a = c`. -/
private theorem eq_of_comp_id_of_comp_id {C : Type*} [Category C] {X Z : C}
    (a : X ⟶ Z) (b : Z ⟶ X) (c : X ⟶ Z) (h1 : a ≫ b = 𝟙 X) (h2 : b ≫ c = 𝟙 Z) : a = c := by
  rw [← Category.comp_id a, ← h2, ← Category.assoc, h1, Category.id_comp]

/-- The unit of the scalar equivalence at the class of `Y`, followed by the presentation of that
class over the lifted ring, is the image in the derived category of the inverse counit of the
equivalence of complexes. -/
theorem scalarEquivalence_unitIso_hom_app_Q_comp (B : Type u) [CommRing B]
    (Y : CochainComplex (ModuleCat.{max u v} B) ℤ) :
    (scalarEquivalence.{u, v} B).unitIso.hom.app (DerivedCategory.Q.obj Y) ≫
        (scalarEquivalence.{u, v} B).inverse.map (scalarLiftQObjIso.{u, v} B Y).hom ≫
          (scalarEquivalenceInverseFactors.{u, v} B).hom.app
            (((ModuleCat.restrictScalars.{max u v}
              (ULift.ringEquiv : ULift.{v} B ≃+* B).toRingHom).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y) =
      DerivedCategory.Q.map (scalarLiftCounitInv.{u, v} B Y) := by
  have hinv : (scalarEquivalence.{u, v} B).unitIso.inv.app (DerivedCategory.Q.obj Y) =
      (scalarEquivalence.{u, v} B).inverse.map (scalarLiftQObjIso.{u, v} B Y).hom ≫
        (scalarEquivalenceInverseFactors.{u, v} B).hom.app
            (((ModuleCat.restrictScalars.{max u v}
              (ULift.ringEquiv : ULift.{v} B ≃+* B).toRingHom).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y) ≫
          DerivedCategory.Q.map ((uliftComplexEquivalence.{u, v} B).counitIso.hom.app Y) :=
    (derivedScalarEquivalence_counit_app.{u, v} B _).symm.trans
      (derivedScalarEquivalence_counit_app_Q.{u, v} B Y)
  have key : ((scalarEquivalence.{u, v} B).unitIso.hom.app (DerivedCategory.Q.obj Y) ≫
        (scalarEquivalence.{u, v} B).inverse.map (scalarLiftQObjIso.{u, v} B Y).hom ≫
          (scalarEquivalenceInverseFactors.{u, v} B).hom.app
            (((ModuleCat.restrictScalars.{max u v}
              (ULift.ringEquiv : ULift.{v} B ≃+* B).toRingHom).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Y)) ≫
      DerivedCategory.Q.map ((uliftComplexEquivalence.{u, v} B).counitIso.hom.app Y) = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← hinv]
    exact (scalarEquivalence.{u, v} B).unitIso.hom_inv_id_app _
  have hcancel : DerivedCategory.Q.map ((uliftComplexEquivalence.{u, v} B).counitIso.hom.app Y) ≫
      DerivedCategory.Q.map ((uliftComplexEquivalence.{u, v} B).counitIso.inv.app Y) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  exact eq_of_comp_id_of_comp_id _ _ _ key hcancel

end Unit

section UnitChain

attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- The chain map the scalar lift of degreewise extension of scalars is the adjunct of. -/
def scalarLiftExtendUnitChain (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L ⟶
    ((ModuleCat.restrictScalars.{max uR uA uM}
        (((ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom.comp f).comp
          (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
      (((ModuleCat.restrictScalars.{max uR uA uM}
          (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L)) :=
  ((ModuleCat.restrictScalars.{max uR uA uM}
      (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
    (ComplexShape.up ℤ)).map
      (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).unit.app L ≫
        ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          (scalarLiftCounitInv.{uA, max uR uA uM} A
            (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj L))) ≫
    scalarRestrictionChainComparison.{uR, uA, uM} f
      (((ModuleCat.restrictScalars.{max uR uA uM}
          (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L))

/-- The scalar lift of degreewise extension of scalars, as a chain map. -/
theorem exists_scalarLiftExtendComparison
    (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    letI : (ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM}
        (((ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom.comp f).comp
          (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom)).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
        (((ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom.comp f).comp
          (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom)).isLeftAdjoint
    ∃ c₀ : ((ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM}
          (((ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom.comp f).comp
            (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          (((ModuleCat.restrictScalars.{max uR uA uM}
              (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L) ⟶
        ((ModuleCat.restrictScalars.{max uR uA uM}
            (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L),
      ((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
              (((ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom.comp f).comp
                (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+*
                  R).toRingHom)).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app
            (((ModuleCat.restrictScalars.{max uR uA uM}
                (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj L) ≫
          ((ModuleCat.restrictScalars.{max uR uA uM}
              (((ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom.comp f).comp
                (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+*
                  R).toRingHom)).mapHomologicalComplex (ComplexShape.up ℤ)).map c₀ =
        scalarLiftExtendUnitChain.{uR, uA, uM} f L := by
  refine ⟨(((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
      (((ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom.comp f).comp
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom)).mapHomologicalComplex
    (ComplexShape.up ℤ)).homEquiv _ _).symm (scalarLiftExtendUnitChain.{uR, uA, uM} f L), ?_⟩
  exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

end UnitChain

end DCAG.DerivedHom.BaseChange
