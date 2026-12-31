/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/ScalarLiftExtendComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.Categories.Adjunction.UniqueCompTranspose
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.ScalarLiftUnitChain

/-!
# Lifting scalars and extending scalars in the derived category

Let `f : R → A` be a homomorphism of commutative rings, and `R'` and `A'` the lifts of `R` and `A`
to a larger universe. Lifting scalars to `R'` and extending them to `A'` is a left adjoint of the
same functor as extending scalars to `A` and lifting them to `A'`, so the two are isomorphic in the
derived category. This file computes the isomorphism at the class of a complex `L`: it is the class
of the chain map whose transpose is `m ↦ 1 ⊗ m`.

Both sides are determined by their transposes under the adjunction over the lifted rings, and the
two transposes are computed separately.

## Main results

* `DCAG.DerivedHom.BaseChange.scalarLiftExtendTransposeValue`: the transpose of the isomorphism.
* `DCAG.DerivedHom.BaseChange.liftedExtensionUnit_comp_alphaB_eq`: the transpose of the class of the
  chain map.
* `DCAG.DerivedHom.BaseChange.derivedExtensionScalarsLiftIso_hom_app_comp_comparison`: the
  isomorphism, followed by the comparison with extension of scalars of complexes.
* `DCAG.DerivedHom.BaseChange.derivedExtensionScalarsLiftIso_hom_app_of_kFlat`: the isomorphism at a
  K-flat complex.

## References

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

/-- Let `s ≫ i = c ≫ k`, `η ≫ U c = q ≫ j`, `j ≫ U k = r ≫ j'` and `j' ≫ h = 𝟙`. Then
`(η ≫ U s) ≫ U i ≫ h = q ≫ r`. -/
private theorem unit_comp_map_comp_factors_eq {C D : Type*} [Category* C] [Category* D] (U : C ⥤ D)
    {a b s₀ z : C} {x y w : D} {η : x ⟶ U.obj a} {s : a ⟶ s₀} {i : s₀ ⟶ z} {c : a ⟶ b} {k : b ⟶ z}
    {q : x ⟶ y} {j : y ⟶ U.obj b} {r : y ⟶ w} {j' : w ⟶ U.obj z} {h : U.obj z ⟶ w}
    (h₁ : s ≫ i = c ≫ k) (h₂ : η ≫ U.map c = q ≫ j) (h₃ : j ≫ U.map k = r ≫ j')
    (h₄ : j' ≫ h = 𝟙 w) : (η ≫ U.map s) ≫ U.map i ≫ h = q ≫ r := by
  rw [Category.assoc, ← U.map_comp_assoc, h₁, U.map_comp_assoc, reassoc_of% h₂, reassoc_of% h₃, h₄,
    Category.comp_id]

/-- The unit of the derived extension of scalars at the class of `L`, followed by the restriction of
the transpose of `comparison` under the lift of scalars over `A`, is the class of the unit of
extension of scalars at `L`, followed by the inverse counit of the lift. -/
theorem derivedExtensionScalarsAdjunction_unit_comp_scalarLiftTransport :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    ∀ (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]
    (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ),
    let adj := derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison
    let S := scalarEquivalence.{uA, max uR uA uM} A
    let U := (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory
    let YP := ((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let ZZ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj YP
    let CZ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ZZ
    (adj.unit.app (DerivedCategory.Q.obj L) ≫
          U.map (S.toAdjunction.unit.app (F.obj (DerivedCategory.Q.obj L)) ≫
            S.inverse.map (S.functor.map (comparison.app L) ≫
              (scalarLiftQObjIso.{uA, max uR uA uM} A YP).hom))) ≫
        U.map ((scalarEquivalenceInverseFactors.{uA, max uR uA uM} A).hom.app ZZ) ≫
          (ModuleCat.restrictScalars.{max uR uA uM, uR,
            uA} f).mapDerivedCategoryFactors.hom.app CZ =
      DerivedCategory.Q.map
        (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app L ≫
          ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (scalarLiftCounitInv.{uA, max uR uA uM} A YP)) := by
  intro F comparison hF L adj S U YP ZZ CZ
  have := hF
  let r := scalarLiftCounitInv.{uA, max uR uA uM} A YP
  have h₁ : (S.toAdjunction.unit.app (F.obj (DerivedCategory.Q.obj L)) ≫
        S.inverse.map (S.functor.map (comparison.app L) ≫
          (scalarLiftQObjIso.{uA, max uR uA uM} A YP).hom)) ≫
        (scalarEquivalenceInverseFactors.{uA, max uR uA uM} A).hom.app ZZ =
      comparison.app L ≫ DerivedCategory.Q.map r := by
    have hn : S.unitIso.hom.app (F.obj (DerivedCategory.Q.obj L)) ≫
        S.inverse.map (S.functor.map (comparison.app L)) =
        comparison.app L ≫ S.unitIso.hom.app (DerivedCategory.Q.obj YP) :=
      (S.unitIso.hom.naturality (comparison.app L)).symm
    rw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
      ((Category.assoc _ _ _).trans (congrArg (comparison.app L ≫ ·)
        (scalarEquivalence_unitIso_hom_app_Q_comp.{uA, max uR uA uM} A YP))))
  exact (unit_comp_map_comp_factors_eq U h₁
    (derivedExtensionScalarsAdjunction_unit_app.{uR, uA, uM} f F comparison L)
    ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.naturality
      r).symm (Iso.inv_hom_id_app _ _)).trans (DerivedCategory.Q.map_comp _ _).symm

/-- The transpose of the isomorphism of lifted and extended scalars at the class of `L`, over the
lift of `R`, is the class of `scalarLiftExtendUnitChain`. -/
theorem scalarLiftExtendTransposeValue :
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    ∀ (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]
    (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ),
    let adj := derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison
    let E := scalarEquivalence.{uR, max uR uA uM} R
    let S := scalarEquivalence.{uA, max uR uA uM} A
    let U := (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let YP := ((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let ZZ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj YP
    E.functor.map ((adj.unit.app (DerivedCategory.Q.obj L) ≫
            U.map (S.toAdjunction.unit.app (F.obj (DerivedCategory.Q.obj L)) ≫
              S.inverse.map (S.functor.map (comparison.app L) ≫
                (scalarLiftQObjIso.{uA, max uR uA uM} A YP).hom))) ≫
          (scalarRestrictionIso.{uR, uA, uM} f).hom.app (DerivedCategory.Q.obj ZZ)) ≫
        E.counitIso.hom.app (V.obj (DerivedCategory.Q.obj ZZ)) ≫
          (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategoryFactors.hom.app ZZ =
      ((scalarLiftQObjIso.{uR, max uR uA uM} R L).hom ≫
          DerivedCategory.Q.map (scalarLiftExtendUnitChain.{uR, uA, uM} f L) :
        E.functor.obj (DerivedCategory.Q.obj L) ⟶
          ((ModuleCat.restrictScalars.{max uR uA uM} f').mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj ZZ) := by
  intro f' F comparison hF L adj E S U V YP ZZ
  have := hF
  have hs7 := scalarRestrictionIso_hom_app_Q_comp_counit.{uR, uA, uM} f ZZ
    (DerivedCategory.Q.obj L) (adj.unit.app (DerivedCategory.Q.obj L) ≫
      U.map (S.toAdjunction.unit.app (F.obj (DerivedCategory.Q.obj L)) ≫
        S.inverse.map (S.functor.map (comparison.app L) ≫
          (scalarLiftQObjIso.{uA, max uR uA uM} A YP).hom)))
  have hs8 := derivedExtensionScalarsAdjunction_unit_comp_scalarLiftTransport.{uR, uA, uM}
    f F comparison L
  have hs9 := scalarEquivalence_functor_map_Q_map_comp_scalarLiftQObjIso.{uR, max uR uA uM} R
    (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).unit.app L ≫
      ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (scalarLiftCounitInv.{uA, max uR uA uM} A YP))
  have hfin : DerivedCategory.Q.map (((ModuleCat.restrictScalars.{max uR uA uM}
            (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
          (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).unit.app L ≫
            ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).map (scalarLiftCounitInv.{uA, max uR uA uM} A YP))) ≫
        DerivedCategory.Q.map (scalarRestrictionChainComparison.{uR, uA, uM} f ZZ) =
      DerivedCategory.Q.map (scalarLiftExtendUnitChain.{uR, uA, uM} f L) :=
    (DerivedCategory.Q.map_comp _ _).symm
  exact CategoryTheory.Functor.map_comp_eq_comp_of_chain E.functor hs7 hs8 hs9 hfin

/-- Let `c₀` be a chain map with the transpose `scalarLiftExtendUnitChain`. The transpose of its
class under the derived adjunction over the lifted rings is the class of
`scalarLiftExtendUnitChain`. -/
theorem liftedExtensionUnit_comp_alphaB_eq
    (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    let T := canonicalDerivedTensorChangeOfRings f'
      (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM}
        (ULift.{max uR uA uM} A)) ℤ)
    let K₀ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let ZZ := ((ModuleCat.restrictScalars.{max uR uA uM}
          (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj L)
    ∀ (c₀ : ((ModuleCat.extendScalars.{max uR uA uM, max uR uA uM,
          max uR uA uM} f').mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀ ⟶ ZZ)
      (_hc₀ : ((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').mapHomologicalComplex
              (ComplexShape.up ℤ)).unit.app K₀ ≫
          ((ModuleCat.restrictScalars.{max uR uA uM} f').mapHomologicalComplex
            (ComplexShape.up ℤ)).map c₀ =
        (scalarLiftExtendUnitChain.{uR, uA, uM} f L :
          K₀ ⟶ ((ModuleCat.restrictScalars.{max uR uA uM} f').mapHomologicalComplex
            (ComplexShape.up ℤ)).obj ZZ)),
    ((@derivedExtensionScalarsAdjunction _ _ _ _ f' _ _ T.B T.alphaB
                T.isLeftDerivedB).unit.app (DerivedCategory.Q.obj K₀) ≫
          (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory.map
            (T.alphaB.app K₀ ≫ DerivedCategory.Q.map c₀)) ≫
        (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategoryFactors.hom.app ZZ =
      (DerivedCategory.Q.map (scalarLiftExtendUnitChain.{uR, uA, uM} f L) :
        DerivedCategory.Q.obj K₀ ⟶
          ((ModuleCat.restrictScalars.{max uR uA uM} f').mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj ZZ) := by
  intro f' T K₀ ZZ c₀ hc₀
  refine (Adjunction.unit_comp_map_comp_iso_hom_eq
      (@derivedExtensionScalarsAdjunction _ _ _ _ f' (HasDerivedCategory.standard _)
        (HasDerivedCategory.standard _) T.B T.alphaB T.isLeftDerivedB)
      ((ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategoryFactors.app ZZ)
      (@derivedExtensionScalarsAdjunction_unit_app _ _ _ _ f' (HasDerivedCategory.standard _)
        (HasDerivedCategory.standard _) T.B T.alphaB T.isLeftDerivedB K₀)
      (((ModuleCat.restrictScalars.{max uR uA uM}
        f').mapDerivedCategoryFactors.inv.naturality c₀).symm)).trans ?_
  exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    (congrArg (fun m ↦ DerivedCategory.Q.map m) hc₀)

/-- The isomorphism of lifted and extended scalars at the class of `L`, followed by `comparison`, is
the class of `c₀`. -/
theorem derivedExtensionScalarsLiftIso_hom_app_comp_comparison :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    ∀ (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]
    (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ),
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    let adj := derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison
    let E := scalarEquivalence.{uR, max uR uA uM} R
    let S := scalarEquivalence.{uA, max uR uA uM} A
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let T := canonicalDerivedTensorChangeOfRings f'
      (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM}
        (ULift.{max uR uA uM} A)) ℤ)
    let adj' := @derivedExtensionScalarsAdjunction _ _ _ _ f' _ _ T.B T.alphaB T.isLeftDerivedB
    let δ : S.inverse ⋙ U ≅ V ⋙ E.inverse := scalarRestrictionIso.{uR, uA, uM} f
    let eF : E.functor ⋙ T.B ≅ F ⋙ S.functor :=
      (E.toAdjunction.comp adj').leftAdjointUniq ((adj.comp S.toAdjunction).ofNatIsoRight δ)
    let K₀ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let YP := ((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let ZZ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj YP
    ∀ (c₀ : ((ModuleCat.extendScalars.{max uR uA uM, max uR uA uM,
          max uR uA uM} f').mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀ ⟶ ZZ)
      (_hc₀ : ((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').mapHomologicalComplex
              (ComplexShape.up ℤ)).unit.app K₀ ≫
          ((ModuleCat.restrictScalars.{max uR uA uM} f').mapHomologicalComplex
            (ComplexShape.up ℤ)).map c₀ =
        (scalarLiftExtendUnitChain.{uR, uA, uM} f L :
          K₀ ⟶ ((ModuleCat.restrictScalars.{max uR uA uM} f').mapHomologicalComplex
            (ComplexShape.up ℤ)).obj ZZ)),
    T.B.map (scalarLiftQObjIso.{uR, max uR uA uM} R L).inv ≫
          eF.hom.app (DerivedCategory.Q.obj L) ≫
            S.functor.map (comparison.app L) ≫
              (scalarLiftQObjIso.{uA, max uR uA uM} A YP).hom =
      T.alphaB.app K₀ ≫ DerivedCategory.Q.map c₀ := by
  intro F comparison hF L f' adj E S U V T adj' δ eF K₀ YP ZZ c₀ hc₀
  have := hF
  have := T.isLeftDerivedB
  have hA := Adjunction.unit_comp_map_leftAdjointUniq_comp_ofNatIsoRight_hom_app_iso_comp
    E S adj' adj δ (DerivedCategory.Q.obj L) (scalarLiftQObjIso.{uR, max uR uA uM} R L)
    (DerivedCategory.Q.obj ZZ) (S.functor.map (comparison.app L) ≫
      (scalarLiftQObjIso.{uA, max uR uA uM} A YP).hom) _ rfl
  exact Adjunction.eq_comp_of_transpose_value adj' E.functor
    (scalarLiftQObjIso.{uR, max uR uA uM} R L)
    ((ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategoryFactors.app ZZ)
    hA (scalarLiftExtendTransposeValue.{uR, uA, uM} f F comparison L)
    (liftedExtensionUnit_comp_alphaB_eq.{uR, uA, uM} f L c₀ hc₀)

/-- If `Bf i⁻¹ ≫ a ≫ b ≫ j = h`, then `a ≫ b = Bf i ≫ h ≫ j⁻¹`. -/
private theorem comp_eq_of_map_inv_comp_comp {C D : Type*} [Category* C] [Category* D]
    (Bf : C ⥤ D) {X Y : C} (i : X ≅ Y) {Z₁ Z₂ Z₃ : D}
    {a : Bf.obj X ⟶ Z₁} {b : Z₁ ⟶ Z₂} (j : Z₂ ≅ Z₃) {h : Bf.obj Y ⟶ Z₃}
    (e : Bf.map i.inv ≫ a ≫ b ≫ j.hom = h) :
    a ≫ b = (Bf.map i.hom ≫ h) ≫ j.inv := by
  rw [← e]
  simp

/-- If `g ≫ i = h`, then `g = h ≫ i⁻¹`. -/
private theorem eq_comp_iso_inv {C : Type*} [Category C] {X Y Z : C} (i : Y ≅ Z)
    {g : X ⟶ Y} {h : X ⟶ Z} (e : g ≫ i.hom = h) : g = h ≫ i.inv := by
  rw [← e, Category.assoc, i.hom_inv_id, Category.comp_id]

/-- Let `L` be K-flat. The isomorphism of lifted and extended scalars at the class of `L` is the
class of `c₀`, followed by the inverse of `comparison`. -/
theorem derivedExtensionScalarsLiftIso_hom_app_of_kFlat
    (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hL : CochainComplex.KFlat.{uR, max uM uA} L) :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    ∀ (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))],
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    let adj := derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison
    let E := scalarEquivalence.{uR, max uR uA uM} R
    let S := scalarEquivalence.{uA, max uR uA uM} A
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let T := canonicalDerivedTensorChangeOfRings f'
      (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM}
        (ULift.{max uR uA uM} A)) ℤ)
    let adj' := @derivedExtensionScalarsAdjunction _ _ _ _ f' _ _ T.B T.alphaB T.isLeftDerivedB
    let δ : S.inverse ⋙ U ≅ V ⋙ E.inverse := scalarRestrictionIso.{uR, uA, uM} f
    let eF : E.functor ⋙ T.B ≅ F ⋙ S.functor :=
      (E.toAdjunction.comp adj').leftAdjointUniq ((adj.comp S.toAdjunction).ofNatIsoRight δ)
    let K₀ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let YP := ((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let ZZ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj YP
    letI : IsIso (comparison.app L) :=
      isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison L hL
    ∀ (c₀ : ((ModuleCat.extendScalars.{max uR uA uM, max uR uA uM,
          max uR uA uM} f').mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀ ⟶ ZZ)
      (_hc₀ : ((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').mapHomologicalComplex
              (ComplexShape.up ℤ)).unit.app K₀ ≫
          ((ModuleCat.restrictScalars.{max uR uA uM} f').mapHomologicalComplex
            (ComplexShape.up ℤ)).map c₀ =
        (scalarLiftExtendUnitChain.{uR, uA, uM} f L :
          K₀ ⟶ ((ModuleCat.restrictScalars.{max uR uA uM} f').mapHomologicalComplex
            (ComplexShape.up ℤ)).obj ZZ)),
    eF.hom.app (DerivedCategory.Q.obj L) =
      ((T.B.map (scalarLiftQObjIso.{uR, max uR uA uM} R L).hom ≫
              (T.alphaB.app K₀ ≫ DerivedCategory.Q.map c₀)) ≫
          (scalarLiftQObjIso.{uA, max uR uA uM} A YP).inv) ≫
        S.functor.map (inv (comparison.app L)) := by
  intro F comparison hF f' adj E S U V T adj' δ eF K₀ YP ZZ c₀ hc₀
  have := hF
  have : IsIso (comparison.app L) :=
    isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison L hL
  exact eq_comp_iso_inv (S.functor.mapIso (asIso (comparison.app L)))
    (comp_eq_of_map_inv_comp_comp T.B (scalarLiftQObjIso.{uR, max uR uA uM} R L)
      (scalarLiftQObjIso.{uA, max uR uA uM} A YP)
      (derivedExtensionScalarsLiftIso_hom_app_comp_comparison.{uR, uA, uM} f F comparison L c₀ hc₀))

end DCAG.DerivedHom.BaseChange

end
