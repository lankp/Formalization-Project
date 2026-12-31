/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangePrefixChainMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsTransportClass

/-!
# The unit of derived base change at a K-flat complex, as a localized chain map

## Main results

* `DCAG.DerivedHom.BaseChange.functor_map_unit_comp_eq_scalarLift` -- the scalar lift of the
  [stacks 068I] prefix, followed by the scalar-lift presentation of the restricted target, is the
  scalar-lift presentation of `K` followed by the localization of the degreewise unit of the
  extension--restriction adjunction and the restriction of the given chain map.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor DCAG.DerivedHom
open DCAG.DerivedHom.ScalarTransportedInternalHom
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace DCAG.DerivedHom.BaseChange

attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

include hF in
/-- Let `K` be K-flat, `Y` a cochain complex of `A`-modules, and let `nmor : F (Q K) ⟶ Q Y` be the
comparison at `K` followed by the localization of a chain map `m`.  Then the unit of
[stacks 0GMT] at `Q K`, followed by the restriction along `f` of `nmor` and the factorization of
derived restriction along `f`, is -- after the scalar lift over `R` and the scalar-lift
presentation of the restriction of `Y` -- the scalar-lift presentation of `K` followed by the
localization of the lift of the degreewise unit composed with the restriction of `m`. -/
theorem functor_map_unit_comp_eq_scalarLift
    (K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : CochainComplex.KFlat.{uR, max uM uA} K)
    (Y : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (nmor : F.obj (DerivedCategory.Q.obj K) ⟶ DerivedCategory.Q.obj Y)
    (m : ((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ⟶ Y)
    (hm : nmor = comparison.app K ≫ DerivedCategory.Q.map m) :
    (scalarEquivalence.{uR, max uR uA uM} R).functor.map
          ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
              (DerivedCategory.Q.obj K) ≫
            (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map nmor ≫
              (ModuleCat.restrictScalars.{max uR uA uM, uR,
                uA} f).mapDerivedCategoryFactors.hom.app Y) ≫
        (scalarLiftQObjIso.{uR, max uR uA uM} R
          (((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Y)).hom =
      (scalarLiftQObjIso.{uR, max uR uA uM} R K).hom ≫
        DerivedCategory.Q.map (((ModuleCat.restrictScalars.{max uR uA uM}
            (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
            (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
                (ComplexShape.up ℤ)).unit.app K ≫
              ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
                (ComplexShape.up ℤ)).map m)) := by
  have : IsIso (comparison.app K) :=
    isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison K hK
  subst hm
  have hcancel := (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map_comp
    (inv (comparison.app K)) (comparison.app K)
  rw [IsIso.inv_hom_id, CategoryTheory.Functor.map_id] at hcancel
  have hnat :=
    (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.hom.naturality m
  dsimp only [Functor.comp_map] at hnat
  have hpre : (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
          (DerivedCategory.Q.obj K) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
            (comparison.app K ≫ DerivedCategory.Q.map m) ≫
          (ModuleCat.restrictScalars.{max uR uA uM, uR,
            uA} f).mapDerivedCategoryFactors.hom.app Y =
      DerivedCategory.Q.map
        (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app K ≫
          ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).map m) := by
    simp only [derivedExtensionScalarsAdjunction_unit_app_eq_of_kFlat.{uR, uA, uM} f F comparison K
      hK, Functor.map_comp, Category.assoc, ← reassoc_of% hcancel, hnat,
      Iso.inv_hom_id_app_assoc]
  rw [hpre]
  exact scalarEquivalence_functor_map_Q_map_comp_scalarLiftQObjIso.{uR, max uR uA uM} R _

include hF in
/-- The unit of derived base change at `Q K`, followed by a localized chain map, is a localized
chain map after the scalar lift. -/
theorem prefix_eq_scalarLiftQObjIso_comp_Q_map
    (K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : CochainComplex.KFlat.{uR, max uM uA} K)
    (Z : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ) :
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    ∀ (N : DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)))
      (t : F.obj (DerivedCategory.Q.obj K) ⟶
        (scalarEquivalence.{uA, max uR uA uM} A).inverse.obj N)
      (ψ : N ⟶ DerivedCategory.Q.obj Z)
      (p : (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory.obj N ⟶
        DerivedCategory.Q.obj (((ModuleCat.restrictScalars.{max uR uA uM}
          f').mapHomologicalComplex (ComplexShape.up ℤ)).obj Z))
      (m : ((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K ⟶
        ((ModuleCat.restrictScalars.{max uR uA uM}
          (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Z)
      (_hp : p = (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory.map ψ ≫
        (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategoryFactors.hom.app Z)
      (_hm : t ≫ (scalarEquivalence.{uA, max uR uA uM} A).inverse.map ψ ≫
          (scalarEquivalenceInverseFactors.{uA, max uR uA uM} A).hom.app Z =
        comparison.app K ≫ DerivedCategory.Q.map m),
    (scalarEquivalence.{uR, max uR uA uM} R).functor.map
          ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
              (DerivedCategory.Q.obj K) ≫
            (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map t) ≫
        ((scalarEquivalence.{uR, max uR uA uM} R).functor.map
              ((scalarRestrictionIso.{uR, uA, uM} f).hom.app N) ≫
            (scalarEquivalence.{uR, max uR uA uM} R).counitIso.hom.app
              ((ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory.obj N)) ≫ p =
      ((scalarLiftQObjIso.{uR, max uR uA uM} R K).hom ≫
        DerivedCategory.Q.map
          (((ModuleCat.restrictScalars.{max uR uA uM}
              (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
              (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
                  (ComplexShape.up ℤ)).unit.app K ≫
                ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
                  (ComplexShape.up ℤ)).map m) ≫
            scalarRestrictionChainComparison.{uR, uA, uM} f Z) :
        (scalarEquivalence.{uR, max uR uA uM} R).functor.obj (DerivedCategory.Q.obj K) ⟶
          DerivedCategory.Q.obj (((ModuleCat.restrictScalars.{max uR uA uM}
            f').mapHomologicalComplex (ComplexShape.up ℤ)).obj Z)) := by
  intro f' N t ψ p m hp hm
  subst hp
  have h₁ := scalarRestrictionIso_hom_comp_counit_comp_eq.{uR, uA, uM} f Z
    (DerivedCategory.Q.obj K) N
    ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
        (DerivedCategory.Q.obj K) ≫
      (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map t) ψ
  have h₂ := functor_map_unit_comp_eq_scalarLift.{uR, uA, uM} f F comparison K hK
    (((ModuleCat.restrictScalars.{max uR uA uM}
      (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Z) _ m hm
  simp only [Category.assoc, CategoryTheory.Functor.map_comp] at h₁ h₂ ⊢
  rw [h₁, reassoc_of% h₂]

end DCAG.DerivedHom.BaseChange
