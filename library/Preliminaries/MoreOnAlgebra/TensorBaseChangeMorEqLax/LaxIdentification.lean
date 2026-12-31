/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeMorEqLax/
LaxIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.ScalarLiftExtendComparison
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeMorEqLax.ScalarLiftComparisons
public import Preliminaries.MoreOnAlgebra.TransportedMonoidalUnitChain
import Preliminaries.MoreOnAlgebra.HomComplex.Linear
import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ChangeOfRingsTranspose
import Preliminaries.MoreOnAlgebra.TensorBaseChangeTransposeKFlat
import Preliminaries.MoreOnAlgebra.TensorBaseChangeTransposedTensorSide

/-!
# The two base change morphisms of a derived tensor product agree

Let `f : R → A` be a homomorphism of commutative rings. There are two morphisms
`(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ⟶ (K ⊗ᴸ_R L) ⊗ᴸ_R A`: `tensorBaseChangeMor` comes from the
isomorphism of tensor products of complexes, and `derivedTensorBaseChange` from the adjunctions of
restriction of scalars and derived Hom. They are equal at two K-flat complexes.

Both are computed over the lifts of `R` and `A` to one universe, by maps into a K-injective complex.

## Main results

* `Dualizing.exists_transpose_uncurry_eq`: the transpose of a chain map into a restricted complex of
  homomorphisms, and the morphism on the tensor product that it gives.
* `Dualizing.unitSide_degreewise`: the unit of the derived adjunction at `K ⊗ L`, over the lifts.
* `Dualizing.tensorBaseChangeMor_eq_derivedTensorBaseChange_of_kFlat`: the two morphisms agree.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

open CategoryTheory.Functor DCAG.DerivedHom
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars

universe uR uA uM

attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

/-- A composition of six morphisms, with the three in the middle replaced. -/
theorem reassoc_five {C : Type*} [Category C] {A₀ A B X Y Z W Y₁ Y₂ Y₃ : C} (p₁ : A₀ ⟶ A)
    (p₂ : A ⟶ B) (x : B ⟶ X) (st : X ⟶ Y) (ve : Y ⟶ Z) (ta : Z ⟶ W) (c : B ⟶ Y₁)
    (fi : Y₁ ⟶ Y₂) (vs : Y₂ ⟶ Y₃) (vS : Y₃ ⟶ Z) (h : x ≫ st ≫ ve = c ≫ fi ≫ vs ≫ vS) :
    p₁ ≫ p₂ ≫ x ≫ st ≫ ve ≫ ta = (p₁ ≫ p₂ ≫ c ≫ fi ≫ vs) ≫ vS ≫ ta := by
  simp only [Category.assoc, reassoc_of% h]

/-- The image of a composition of four morphisms, the first two taken together. -/
theorem map_comp₄ {C D : Type*} [Category C] [Category D] (Q : C ⥤ D) {X₀ X₁ X₂ X₃ X₄ : C}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) :
    Q.map (a ≫ b ≫ c ≫ d) = Q.map (a ≫ b) ≫ Q.map c ≫ Q.map d := by
  simp only [Functor.map_comp, Category.assoc]

/-- Let `x = c ≫ r ≫ q`, with `q` an isomorphism, and `p = q⁻¹ ≫ j`. If `r ≫ j = i ≫ V n` and
`n ≫ e = s ≫ t`, then `x ≫ p ≫ V e = c ≫ i ≫ V s ≫ V t`. -/
theorem comp_inv_comp_map_eq {C D : Type*} [Category C] [Category D] (V : C ⥤ D) {X₁ X₂ X₃ X₄ : C}
    {Y₁ Y₂ Y₃ Y₄ : D} {x : Y₁ ⟶ Y₄} {c : Y₁ ⟶ Y₂} {r : Y₂ ⟶ Y₃} {q : Y₃ ⟶ Y₄} [IsIso q]
    {p : Y₄ ⟶ V.obj X₂} {j : Y₃ ⟶ V.obj X₂} {i : Y₂ ⟶ V.obj X₁} {n : X₁ ⟶ X₂} {e : X₂ ⟶ X₄}
    {s : X₁ ⟶ X₃} {t : X₃ ⟶ X₄} (hx : x = c ≫ r ≫ q) (hp : p = inv q ≫ j)
    (hn : r ≫ j = i ≫ V.map n) (he : n ≫ e = s ≫ t) :
    x ≫ p ≫ V.map e = c ≫ i ≫ V.map s ≫ V.map t := by
  subst hx hp
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [reassoc_of% hn, ← V.map_comp, he, V.map_comp]

/-- Let `E : C ≌ D`, `U : A₀ ⥤ C`, `Sf : A₀ ⥤ A₁`, `V : A₁ ⥤ D` and `τinv : Sf ⋙ V ⟶ U ⋙ E.functor`.
If `zτ = z' ≫ V (Sf k) ≫ τinv` and `k ≫ g ≫ c = 𝟙`, then the transpose of `zτ` followed by
`U g ≫ U c` is the transpose of `z' ≫ τinv`. -/
theorem transpose_comp_natTrans_comp_cancel {C D A₀ A₁ : Type*} [Category C] [Category D]
    [Category A₀] [Category A₁] (E : C ≌ D) (U : A₀ ⥤ C) (Sf : A₀ ⥤ A₁) (V : A₁ ⥤ D)
    (τinv : Sf ⋙ V ⟶ U ⋙ E.functor) {T : C} {Z : D} {P M M' : A₀}
    (t : T ⟶ E.inverse.obj Z) (z' : Z ⟶ V.obj (Sf.obj P)) (k : P ⟶ M) (g : M ⟶ M')
    (c : M' ⟶ P) (zτ : Z ⟶ E.functor.obj (U.obj M))
    (hzτ : zτ = z' ≫ V.map (Sf.map k) ≫ τinv.app M) (hk : k ≫ g ≫ c = 𝟙 P) :
    (t ≫ (E.inverse.map zτ ≫ E.unitIso.inv.app (U.obj M)) ≫ U.map g) ≫ U.map c =
      t ≫ E.inverse.map (z' ≫ τinv.app P) ≫ E.unitIso.inv.app (U.obj P) := by
  subst hzτ
  have hnat : V.map (Sf.map k) ≫ τinv.app M = τinv.app P ≫ E.functor.map (U.map k) :=
    τinv.naturality k
  have hu : E.inverse.map (E.functor.map (U.map k)) ≫ E.unitIso.inv.app (U.obj M) =
      E.unitIso.inv.app (U.obj P) ≫ U.map k :=
    E.unitIso.inv.naturality (U.map k)
  have hU : U.map k ≫ U.map g ≫ U.map c = 𝟙 _ := by
    rw [← U.map_comp, ← U.map_comp, hk, U.map_id]
  simp only [Category.assoc, Functor.map_comp, hnat, reassoc_of% hu, hU, Category.comp_id]

/-- The unit of extension of scalars at a complex `N` in the derived category, computed over the
lifts of `R` and `A`: there it is the chain map `scalarLiftExtendUnitChain`. -/
theorem unitIso_comp_inverse_map_scalarLiftExtendUnitChain
    (N : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    let f' := liftRingHom.{uR, uA, uM} f
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let S := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uA,
      max uR uA uM} A
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let eN := (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj N
    E.unitIso.hom.app (DerivedCategory.Q.obj N) ≫
        E.inverse.map (_root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uR, max uR uA uM}
          R N).hom ≫
        E.inverse.map (DerivedCategory.Q.map
            (_root_.DCAG.DerivedHom.BaseChange.scalarLiftExtendUnitChain.{uR, uA, uM} f N) ≫
          (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategoryFactors.inv.app _ ≫
          V.map (_root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uA, max uR uA uM}
            A eN).inv) ≫
        (_root_.DCAG.DerivedHom.BaseChange.scalarRestrictionIso.{uR, uA, uM} f).inv.app _ ≫
        U.map (S.unitIso.inv.app (DerivedCategory.Q.obj eN)) =
      DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app N) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.app
          (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj N) := by
  intro f' E S U V eN
  let φ := ((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).unit.app N ≫
    ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
        (_root_.DCAG.DerivedHom.BaseChange.scalarLiftCounitInv.{uA, max uR uA uM} A eN)
  let SIF := _root_.DCAG.DerivedHom.BaseChange.scalarEquivalenceInverseFactors.{uA,
    max uR uA uM} A
  let facU := (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors
  exact _root_.DCAG.DerivedHom.BaseChange.transported_unit_chain_assembly E U S.functor
    S.inverse V _ _ _ _ _ _ _ (DerivedCategory.Q.map φ) _ _ _ _ _ _
    (DerivedCategory.Q.map_comp _ _)
    (DCAG.DerivedHom.BaseChange.scalarEquivalence_functor_map_Q_map_comp_scalarLiftQObjIso.{uR,
      max uR uA uM} R φ).symm
    (DCAG.DerivedHom.BaseChange.unitIso_comp_inverse_map_chain_comp_scalarRestrictionIso_inv.{uR,
      uA, uM} f _)
    (_root_.DCAG.DerivedHom.BaseChange.unit_chain_naturality_step U _ _ _ _ _ _ _
      (DerivedCategory.Q.map_comp _ _)
      (facU.inv.naturality
        (_root_.DCAG.DerivedHom.BaseChange.scalarLiftCounitInv.{uA, max uR uA uM} A eN)))
    (_root_.DCAG.DerivedHom.BaseChange.scalarLift_unit_cancel S _ (SIF.app _) _
      (_root_.DCAG.DerivedHom.BaseChange.scalarEquivalence_unitIso_hom_app_Q_comp.{uA,
        max uR uA uM} A eN))

include hF in
/-- Let `K` and `L` be K-flat. The morphism `K ⊗ᴸ L ⟶ (K ⊗ᴸ L) ⊗ᴸ_R A` built over the lifts from
the unit chain map of `K ⊗ L` and maps `n` and `q` into K-injective complexes is the unit of
extension of scalars. -/
theorem unitSide_degreewise
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let S := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uA,
      max uR uA uM} A
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let δ : S.inverse ⋙ U ≅ V ⋙ E.inverse :=
      _root_.DCAG.DerivedHom.BaseChange.scalarRestrictionIso.{uR, uA, uM} f
    let τ : U ⋙ E.functor ≅ S.functor ⋙ V :=
      Iso.compInverseIso (H := E.symm)
        ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫
          (Functor.associator _ _ _).symm)
    let W := (derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj
      (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)
    let M := F.obj W
    let K₀ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let X₃ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L))
    ∀ (J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ)
      (I : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ℤ)
      [J.IsKInjective] [I.IsKInjective]
      (q : (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
        f').obj J ⟶ I) [QuasiIso q]
      (n : X₃ ⟶ J) [QuasiIso n],
    let eX := _root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uR, max uR uA uM} R L
    let eY := _root_.DCAG.DerivedHom.BaseChange.tensorKFlatKInjectiveLift.{uR, uA, uM} f F
      comparison K L hK hL J n
    letI : IsIso (comparison.app (tensorComplex.{uR, max uR uA uM} K L)) :=
      CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uR, uA, uM} f F
        comparison (tensorComplex.{uR, max uR uA uM} K L)
        (_root_.DCAG.DerivedHom.BaseChange.kFlat_tensorComplex.{uR, max uA uM} K L hK hL)
    ∀ (x : DerivedCategory.Q.obj ((((ModuleCat.restrictScalars.{max uR uA uM}
            (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ⊗ K₀) ⟶ DerivedCategory.Q.obj I),
      x = DerivedCategory.Q.map
          ((restrictScalarsTensorComplexIso
              (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R) K L).hom ≫
            _root_.DCAG.DerivedHom.BaseChange.scalarLiftExtendUnitChain.{uR, uA, uM} f
              (tensorComplex.{uR, max uR uA uM} K L) ≫
            (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM,
                max uR uA uM} f').map n ≫ q) →
      ((derivedTensorComparison.{uR, max uR uA uM} R K L hL).inv ≫
              (E.inverse.map
                      ((DerivedInternalHom.Model.adjunction (ULift.{max uR uA uM} R)).tensor.map
                (((_root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uR,
                        max uR uA uM} R K).hom, eX.hom) :
                  ((E.functor.obj (DerivedCategory.Q.obj K),
                        E.functor.obj (DerivedCategory.Q.obj L)) :
                      DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ×
                        DerivedCategory (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R))) ⟶
                    (DerivedCategory.Q.obj (((ModuleCat.restrictScalars.{max uR uA uM}
                          (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+*
                            R).toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj K),
                      DerivedCategory.Q.obj K₀)) ≫
              ((DerivedInternalHom.Model.adjunction (ULift.{max uR uA uM} R)).tensorIso
                  (((ModuleCat.restrictScalars.{max uR uA uM}
                      (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+*
                        R).toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) K₀
                  (_root_.DCAG.DerivedHom.BaseChange.kFlat_scalarLift.{uR,
                    max uR uA uM} R L hL)).hom ≫
                x ≫
                  (((ModuleCat.restrictScalars.{max uR uA uM}
                              f').mapDerivedCategoryFactors.app J ≪≫
                          @asIso _ _ _ _ (DerivedCategory.Q.map q)
                            ((DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2
                              inferInstance)).inv ≫
                    V.map eY.inv ≫ τ.inv.app M)) ≫
                  E.unitIso.inv.app (U.obj M)) ≫
            U.map (F.map (derivedTensorComparison.{uR, max uR uA uM} R K L hL).hom)) ≫
          U.map (comparison.app (tensorComplex.{uR, max uR uA uM} K L)) =
        DerivedCategory.Q.map
            (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).unit.app (tensorComplex.{uR, max uR uA uM} K L)) ≫
          (ModuleCat.restrictScalars.{max uR uA uM, uR,
              uA} f).mapDerivedCategoryFactors.inv.app
            (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (tensorComplex.{uR, max uR uA uM} K L)) := by
  intro f' E S U V δ τ W M K₀ X₃ J I _ _ q _ n _ eX eY x hx
  subst hx
  let N := tensorComplex.{uR, max uR uA uM} K L
  let eN := (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj N
  let tKCI := _root_.DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uA, uM} f F
    comparison K L hK hL
  have heY : DerivedCategory.Q.map n ≫ eY.inv =
      (_root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uA, max uR uA uM} A eN).inv ≫
        S.functor.map tKCI.inv := by
    simp only [eY, _root_.DCAG.DerivedHom.BaseChange.tensorKFlatKInjectiveLift,
      _root_.DCAG.DerivedHom.BaseChange.tensorKFlatComparisonLiftIso, Iso.trans_inv,
      asIso_inv, IsIso.hom_inv_id_assoc, Functor.mapIso_inv]
    rfl
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 inferInstance
  have hx := comp_inv_comp_map_eq V (q := DerivedCategory.Q.map q) (map_comp₄ _
      (restrictScalarsTensorComplexIso (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R) K L).hom
      (_root_.DCAG.DerivedHom.BaseChange.scalarLiftExtendUnitChain.{uR, uA, uM} f N) _ _) rfl
    ((ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategoryFactors.inv.naturality n) heY
  refine (transpose_comp_natTrans_comp_cancel E U S.functor V τ.inv _ _ tKCI.inv _ _ _
    (reassoc_five _ _ _ _ _ _ _ _ _ _ hx) tKCI.inv_hom_id).trans ?_
  refine (congrArg ((derivedTensorComparison.{uR, max uR uA uM} R K L hL).inv ≫ ·)
    (_root_.DCAG.DerivedHom.BaseChange.inverse_map_comp_transportedIso_inv_comp_unitIso_inv.{uR,
      uA, uM} f (DerivedCategory.Q.obj eN) _)).trans ?_
  refine (_root_.DCAG.DerivedHom.BaseChange.cancel_presentation_glue E.inverse
    (derivedTensorComparison.{uR, max uR uA uM} R K L hL) _ _ _ _ _ _ _ _ _ _
    (DerivedCategory.Q.map_comp _ _)
    (_root_.DCAG.DerivedHom.BaseChange.scalarEquivalence_inverse_map_tensor_scalarLift.{uR,
      max uR uA uM} R K L hL)).trans ?_
  exact unitIso_comp_inverse_map_scalarLiftExtendUnitChain.{uR, uA, uM} f N

/-- The morphism `(A ⊗ K') ⊗ (A ⊗ L') ⟶ J` over the lift of `A` given by `e` and `n`, where `K'` and
`L'` are the complexes `K` and `L` over the lift of `R`. -/
noncomputable def liftedTensorMap (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (e : tensorComplex.{uA, max uR uA uM}
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L))
    {J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ}
    (n : ((scalarLiftFunctor.{uA, max uR uM} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L)) ⟶ J) :=
  (MonoidalCategory.tensorIso (extendScalarsLiftChainIso.{uR, uA, uM} f K)
      (extendScalarsLiftChainIso.{uR, uA, uM} f L)).hom ≫
    (restrictScalarsTensorComplexIso (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A) _ _).hom ≫
      ((scalarLiftFunctor.{uA, max uR uM} A).mapHomologicalComplex
        (ComplexShape.up ℤ)).map e.hom ≫ n

/-- The transpose of `liftedTensorMap`, from the extension of the lift of `K` to the complex of
homomorphisms from the extension of the lift of `L` to `J`. -/
noncomputable def liftedTensorTranspose (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (e : tensorComplex.{uA, max uR uA uM}
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L))
    {J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ}
    (n : ((scalarLiftFunctor.{uA, max uR uM} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L)) ⟶ J) :
    (CochainComplex.ExtendScalars.mapCochainComplex (liftRingHom.{uR, uA, uM} f)).obj
        (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      CochainComplex.HomComplexR (ULift.{max uR uA uM} A)
        ((CochainComplex.ExtendScalars.mapCochainComplex (liftRingHom.{uR, uA, uM} f)).obj
          (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L)) J :=
  DCAG.HomComplex.TensorHomMap.Phi _ _ _ ≫
    DCAG.HomComplex.TensorHomMap.postcomp _ _ _ J (liftedTensorMap.{uR, uA, uM} f K L e n)

/-- The morphism `liftedTensorTranspose`, by the transpose of `e` over the lift of `A`. -/
theorem extendScalarsLiftChainIso_inv_comp_liftedTensorTranspose
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (e : tensorComplex.{uA, max uR uA uM}
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L))
    {J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ}
    (n : ((scalarLiftFunctor.{uA, max uR uM} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L)) ⟶ J) :
    DCAG.HomComplex.TensorHomMap.Phi (ULift.{max uR uA uM} A) _ _ ≫
        DCAG.HomComplex.TensorHomMap.postcomp (ULift.{max uR uA uM} A) _ _ J
          ((restrictScalarsTensorComplexIso (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A)
              ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
              ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L)).hom ≫
            ((scalarLiftFunctor.{uA, max uR uM} A).mapHomologicalComplex
              (ComplexShape.up ℤ)).map e.hom ≫ n) ≫
          DCAG.HomComplex.TensorHomMap.precomp (ULift.{max uR uA uM} A) _ _ J
            (extendScalarsLiftChainIso.{uR, uA, uM} f L).hom =
      (extendScalarsLiftChainIso.{uR, uA, uM} f K).inv ≫
        liftedTensorTranspose.{uR, uA, uM} f K L e n := by
  have hnat := DCAG.HomComplex.TensorHomMap.Phi_natural_mixed (ULift.{max uR uA uM} A) _ _ _ _
    (extendScalarsLiftChainIso.{uR, uA, uM} f K).hom
    (extendScalarsLiftChainIso.{uR, uA, uM} f L).hom
  have hpp := DCAG.ScalarTransport.postcomp_precomp (ULift.{max uR uA uM} A)
    (extendScalarsLiftChainIso.{uR, uA, uM} f L).hom
    ((restrictScalarsTensorComplexIso (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A) _ _).hom ≫
      ((scalarLiftFunctor.{uA, max uR uM} A).mapHomologicalComplex
        (ComplexShape.up ℤ)).map e.hom ≫ n)
  rw [liftedTensorTranspose, liftedTensorMap, MonoidalCategory.tensorIso_hom,
    DCAG.HomComplex.TensorHomMap.postcomp_comp, reassoc_of% hnat]
  exact _root_.DCAG.DerivedHom.BaseChange.eq_inv_hom_comp_of_eq
    (extendScalarsLiftChainIso.{uR, uA, uM} f K) (congrArg (_ ≫ ·) hpp)

include hF in
/-- Let `K` and `L` be K-flat. The transpose of the isomorphism `e` of tensor products, followed by
the comparison of the internal Homs over `A` and its lift, is `comparison` at `K` followed by the
class of a chain map. -/
theorem valuedTranspose_comp_eq_comparison_comp_Q_map
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    let S := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uA,
      max uR uA uM} A
    let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f'
      (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM}
        (ULift.{max uR uA uM} A)) ℤ)
    let HA := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} A)
    let dA := derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A
    let W := (derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj
      (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)
    let M := F.obj W
    let liftA := (ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)
    let _Kt := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K
    let K₀ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let eK := (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K
    let eL := (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L
    let N := tensorComplex.{uR, max uR uA uM} K L
    let X₃ := liftA.obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj N)
    ∀ (J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ)
      [J.IsKInjective] (n : X₃ ⟶ J) [QuasiIso n],
    letI : IsIso (T.alphaB.app K₀) :=
      CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat f'
        T.B T.alphaB K₀
        (_root_.DCAG.DerivedHom.BaseChange.kFlat_scalarLift.{uR, max uR uA uM} R L hL)
    let eX := _root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uR, max uR uA uM} R L
    let eY := _root_.DCAG.DerivedHom.BaseChange.tensorKFlatKInjectiveLift.{uR, uA, uM} f F
      comparison K L hK hL J n
    letI : IsIso (comparison.app N) :=
      CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uR, uA, uM} f F
        comparison N
        (_root_.DCAG.DerivedHom.BaseChange.kFlat_tensorComplex.{uR, max uA uM} K L hK hL)
    letI : IsIso (comparison.app L) :=
      CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uR, uA, uM} f F
        comparison L hL
    ∀ (hFL : IsKFlat.{uA, max uR uA uM} eL) (e : tensorComplex.{uA, max uR uA uM} eK eL ≅
        (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj N),
    let trV : F.obj (DerivedCategory.Q.obj K) ⟶
        dA.hom.obj (Opposite.op (F.obj (DerivedCategory.Q.obj L)), M) :=
      (dA.homEquiv (F.obj (DerivedCategory.Q.obj K)) (F.obj (DerivedCategory.Q.obj L))
            (DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
              N))).symm
          (dA.tensor.map
                ((CategoryTheory.Prod.mkHom (comparison.app K) (comparison.app L) :
                    ((F.obj (DerivedCategory.Q.obj K), F.obj (DerivedCategory.Q.obj L)) :
                      DerivedCategory (ModuleCat.{max uR uA uM} A) ×
                        DerivedCategory (ModuleCat.{max uR uA uM} A)) ⟶
                    (DerivedCategory.Q.obj eK, DerivedCategory.Q.obj eL))) ≫
              (derivedTensorComparison.{uA, max uR uA uM} A eK eL hFL).hom ≫
                DerivedCategory.Q.map e.hom) ≫
        dA.hom.map (𝟙 (Opposite.op (F.obj (DerivedCategory.Q.obj L))),
          (_root_.DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uA, uM} f F
            comparison K L hK hL).inv)
    let eFv :=
      ((T.B.map (_root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uR,
                max uR uA uM} R L).hom ≫
            (T.alphaB.app K₀ ≫ DerivedCategory.Q.map
              (extendScalarsLiftChainIso.{uR, uA, uM} f L).hom)) ≫
          (_root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uA,
            max uR uA uM} A eL).inv) ≫
        S.functor.map (@CategoryTheory.inv _ _ _ _ (comparison.app L)
          (CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uR, uA, uM} f F
            comparison L hL))
    let m₀ := _root_.DCAG.DerivedHom.BaseChange.scalarLiftCounitInv.{uA, max uR uA uM} A eK ≫
      ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map ((extendScalarsLiftChainIso.{uR, uA, uM} f K).inv ≫
            liftedTensorTranspose.{uR, uA, uM} f K L e n)
    trV ≫ S.inverse.map (HA.map (CategoryTheory.Prod.mkHom eFv.op (𝟙 (S.functor.obj M))) ≫
        HA.map (CategoryTheory.Prod.mkHom (T.B.map eX.inv).op eY.hom) ≫
          (_root_.DCAG.DerivedHom.BaseChange.homModelIso
            ((CochainComplex.extendScalarsLarge.{max uR uA uM, max uR uA uM,
              max uR uA uM} f').obj K₀) J (asIso (T.alphaB.app K₀))
            (Iso.refl (DerivedCategory.Q.obj J))).hom) ≫
        (_root_.DCAG.DerivedHom.BaseChange.scalarEquivalenceInverseFactors.{uA,
          max uR uA uM} A).hom.app (CochainComplex.HomComplexR (ULift.{max uR uA uM} A)
            ((CochainComplex.extendScalarsLarge.{max uR uA uM, max uR uA uM,
              max uR uA uM} f').obj K₀) J) =
      comparison.app K ≫ DerivedCategory.Q.map m₀ := by
  intro f' S T HA dA W M liftA _Kt K₀ eK eL N X₃ J hJ n hn eX eY hFL e trV eFv m₀
  refine (Category.assoc _ _ _).trans ?_
  refine (DCAG.DerivedHom.DerivedHomAdjunction.homEquiv_symm_tensor_map_mkHom_assoc dA
    (comparison.app K) (comparison.app L) _ _).trans ?_
  refine congrArg (fun z ↦ comparison.app K ≫ z) ?_
  have : IsIso (T.alphaB.app K₀) :=
    CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat f' T.B T.alphaB K₀
      (_root_.DCAG.DerivedHom.BaseChange.kFlat_scalarLift.{uR, max uR uA uM} R L hL)
  have hL' := CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uR, uA, uM} f F
    comparison L hL
  refine (congrArg (_ ≫ ·)
    (_root_.DCAG.DerivedHom.BaseChange.hom_transport_combine S.inverse S.functor HA
      (comparison.app L) _ eFv (T.B.map eX.inv) eY.hom (CategoryTheory.inv (T.alphaB.app K₀))
      _ _ _ _
      (_root_.DCAG.DerivedHom.BaseChange.inv_comp_map_comp_eFv_cancel T.B S.functor
        (T.alphaB.app K₀) inferInstance eX _ _ (comparison.app L) hL')
      (_root_.DCAG.DerivedHom.BaseChange.map_inv_comp_map_hom_cancel S.functor
        (_root_.DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uA, uM} f F
          comparison K L hK hL) _ _))).trans ?_
  refine (_root_.DCAG.DerivedHom.BaseChange.homEquiv_symm_derivedTensor_comparison_comp_model.{uA,
    max uR uA uM} A eK eL _ hFL e.hom _ J
      (extendScalarsLiftChainIso.{uR, uA, uM} f L).hom n).trans ?_
  exact congrArg (fun z ↦ DerivedCategory.Q.map
    (_root_.DCAG.DerivedHom.BaseChange.scalarLiftCounitInv.{uA, max uR uA uM} A eK ≫
      ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map z))
    (extendScalarsLiftChainIso_inv_comp_liftedTensorTranspose.{uR, uA, uM} f K L e n)

/-- The images of three composable morphisms and a further factor. -/
theorem map_comp₃_comp {C D : Type*} [Category C] [Category D] (V : C ⥤ D) {X₀ X₁ X₂ X₃ : C} {Y : D}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : V.obj X₃ ⟶ Y) :
    V.map a ≫ V.map b ≫ V.map c ≫ d = V.map (a ≫ b ≫ c) ≫ d := by
  simp only [Functor.map_comp, Category.assoc]

/-- A common factor behind an equation of composites. -/
theorem comp_comp_congr_tail {C : Type*} [Category C] {W X Y₁ Y₂ Z V : C}
    {a : W ⟶ X} {b : X ⟶ Z} {x : W ⟶ Y₁} {y : Y₁ ⟶ Y₂} {z : Y₂ ⟶ Z}
    (h : a ≫ b = x ≫ y ≫ z) (τ : Z ⟶ V) : a ≫ b ≫ τ = x ≫ y ≫ z ≫ τ := by
  simpa only [Category.assoc] using congrArg (· ≫ τ) h

/-- Let `L'` and `K'` be the complexes `L` and `K` over the lift of `R`. A chain map `w` from `K'`
to the restriction of `Hom(L' ⊗ A, J)` has a transpose `t`, and the morphism `K' ⊗ L' ⟶ I` given by
`w` and `q` is computed by `t` and the isomorphism `e` of tensor products. -/
theorem exists_transpose_uncurry_eq
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    {e : tensorComplex.{uA, max uR uA uM}
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L)}
    (he : IsTensorBaseChangeIso.{uR, uA, max uR uA uM} f K L e)
    {J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ}
    {I : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ℤ}
    (q : (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
      (liftRingHom.{uR, uA, uM} f)).obj J ⟶ I)
    (w : ((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
        (liftRingHom.{uR, uA, uM} f)).obj (CochainComplex.HomComplexR (ULift.{max uR uA uM} A)
          ((CochainComplex.extendScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
            (liftRingHom.{uR, uA, uM} f)).obj
            (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj L)) J)) :
    ∃ t : (CochainComplex.ExtendScalars.mapCochainComplex (liftRingHom.{uR, uA, uM} f)).obj
          (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ⟶
        CochainComplex.HomComplexR (ULift.{max uR uA uM} A)
          ((CochainComplex.ExtendScalars.mapCochainComplex (liftRingHom.{uR, uA, uM} f)).obj
            (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj L)) J,
      w = ((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
            (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app _ ≫
          (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
            (liftRingHom.{uR, uA, uM} f)).map t ∧
        DerivedInternalHom.Model.uncurry (w ≫
            _root_.DCAG.DerivedHom.BaseChange.homComplexChangeOfRingsMap
              (liftRingHom.{uR, uA, uM} f) _ J I q) =
          (restrictScalarsTensorComplexIso
              (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R) K L).hom ≫
            _root_.DCAG.DerivedHom.BaseChange.scalarLiftExtendUnitChain.{uR, uA, uM} f
              (tensorComplex.{uR, max uR uA uM} K L) ≫
            ((ModuleCat.restrictScalars.{max uR uA uM}
              (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).map
                (transportedMonoidalInvTail.{uR, uA, uM} f K L e ≫
                  DerivedInternalHom.Model.uncurry t) ≫ q := by
  obtain ⟨t, hw, hval⟩ :=
    _root_.DCAG.DerivedHom.BaseChangeIso.exists_uncurry_unit_value.{max uR uA uM}
      (liftRingHom.{uR, uA, uM} f) _ _ J I q w
  rw [extendScalarsMonoidalIso_inv_eq_transport.{uR, uA, uM} f K L he] at hval
  exact ⟨t, hw, hval.trans (comp_comp_congr_tail
    (unit_comp_restrict_transportedMonoidalInv.{uR, uA, uM} f K L e
      (DerivedInternalHom.Model.uncurry t)) q)⟩

/-- The transpose of `liftedTensorMap` gives back `n`. -/
theorem transportedMonoidalInvTail_comp_uncurry_liftedTensorTranspose
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (e : tensorComplex.{uA, max uR uA uM}
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L))
    {J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ}
    (n : ((scalarLiftFunctor.{uA, max uR uM} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L)) ⟶ J) :
    transportedMonoidalInvTail.{uR, uA, uM} f K L e ≫
      DerivedInternalHom.Model.uncurry (liftedTensorTranspose.{uR, uA, uM} f K L e n) = n :=
  (congrArg (transportedMonoidalInvTail.{uR, uA, uM} f K L e ≫ ·)
    (DerivedInternalHom.Model.uncurry_Phi_postcomp _)).trans
      (_root_.DCAG.DerivedHom.BaseChange.three_iso_cancel _ _ _ n)

/-- Two chain maps from the extension of a K-flat complex to a complex of homomorphisms have the
same uncurried morphism in the derived category if their transposes agree there. -/
theorem Q_map_uncurry_eq_of_unit_comp_eq
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L)
    (J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ) [J.IsKInjective]
    (t t' : (CochainComplex.ExtendScalars.mapCochainComplex (liftRingHom.{uR, uA, uM} f)).obj
          (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ⟶
        CochainComplex.HomComplexR (ULift.{max uR uA uM} A)
          ((CochainComplex.ExtendScalars.mapCochainComplex (liftRingHom.{uR, uA, uM} f)).obj
            (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj L)) J)
    (h : DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
          (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app _ ≫
        (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
          (liftRingHom.{uR, uA, uM} f)).map t) =
      DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
          (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app _ ≫
        (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
          (liftRingHom.{uR, uA, uM} f)).map t')) :
    DerivedCategory.Q.map (DerivedInternalHom.Model.uncurry t) =
      DerivedCategory.Q.map (DerivedInternalHom.Model.uncurry t') := by
  let T := canonicalDerivedTensorChangeOfRings (liftRingHom.{uR, uA, uM} f)
    (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM}
      (ULift.{max uR uA uM} A)) ℤ)
  let α : DerivedCategory.Q ⋙ T.B ⟶
      (ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM}
        (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q := T.alphaB
  have : T.B.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso _ (.up ℤ)) := T.isLeftDerivedB
  have hiso : IsIso (α.app (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)) :=
        CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat
    (liftRingHom.{uR, uA, uM} f) T.B T.alphaB _
    (_root_.DCAG.DerivedHom.BaseChange.kFlat_scalarLift.{uR, max uR uA uM} R K hK)
  have key := fun u ↦ DCAG.DerivedHom.BaseChangeIso.Q_map_uncurry_eq_of_unit_comp
    (liftRingHom.{uR, uA, uM} f) T.B α
    (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) _
    (_root_.DCAG.DerivedHom.BaseChange.kFlat_scalarLift.{uR, max uR uA uM} R L hL) J u _ rfl
  refine (key t).trans (Eq.trans ?_ (key t').symm)
  congr 6

/-- The unit of extension of scalars at `K` followed by the restriction of a morphism `t` out of the
extension of the lift of `K`, over the lifts of `R` and `A`. -/
theorem map_unit_comp_scalarRestrictionChainComparison
    (K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    {Z : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ}
    (t : (CochainComplex.ExtendScalars.mapCochainComplex (liftRingHom.{uR, uA, uM} f)).obj
      (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
        Z) :
    ((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app K ≫
          ((ModuleCat.restrictScalars.{max uR uA uM} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
              (_root_.DCAG.DerivedHom.BaseChange.scalarLiftCounitInv.{uA, max uR uA uM} A
                  ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K) ≫
                ((ModuleCat.restrictScalars.{max uR uA uM}
                  (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+*
                    A).symm.toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).map
                      ((extendScalarsLiftChainIso.{uR, uA, uM} f K).inv ≫ t))) ≫
        _root_.DCAG.DerivedHom.BaseChange.scalarRestrictionChainComparison.{uR, uA, uM} f Z =
      ((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
          (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app _ ≫
        (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
          (liftRingHom.{uR, uA, uM} f)).map t := by
  let resf := (ModuleCat.restrictScalars.{max uR uA uM} f).mapHomologicalComplex (ComplexShape.up ℤ)
  let resSym := (ModuleCat.restrictScalars.{max uR uA uM}
    (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)
  refine Eq.trans ?_ (_root_.DCAG.DerivedHom.BaseChange.lifted_unit_generic _
    (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
      (liftRingHom.{uR, uA, uM} f)) (resSym ⋙ resf) _ (extendScalarsLiftChainIso.{uR, uA, uM} f K)
    t _ _ _ (_root_.DCAG.DerivedHom.BaseChange.scalarLiftExtendUnitChain_eq.{uR, uA, uM} f K)
    (_root_.DCAG.DerivedHom.BaseChange.scalarRestrictionChainComparison_naturality.{uR, uA, uM}
      f _))
  exact congrArg (fun z ↦ CategoryTheory.Functor.map _ (_ ≫ z) ≫ _) (resf.map_comp _ _)

include hF in
/-- Let `K` and `L` be K-flat, and `n` a map into a K-injective complex `J`. The transpose of
`tensorBaseChangeMor` at `K` and `L`, read over the lifts of `R` and `A`, is the class of the unit
followed by the transpose of `liftedTensorMap`. -/
theorem exists_tensorBaseChangeMor_prefix_eq
    (D : TotalDerivedExtensionScalars.{uR, max uR uA uM, uA, max uR uA uM + 1,
      max uR uA uM + 1} f)
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    letI : (ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM} f').IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uA uM} f').isLeftAdjoint
    let adj := derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison
    let E := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uR,
      max uR uA uM} R
    let S := _root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uA,
      max uR uA uM} A
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f'
      (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM}
        (ULift.{max uR uA uM} A)) ℤ)
    let adj' := @CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction
      _ _ _ _ f' _ _ T.B T.alphaB T.isLeftDerivedB
    let δ : S.inverse ⋙ U ≅ V ⋙ E.inverse :=
      _root_.DCAG.DerivedHom.BaseChange.scalarRestrictionIso.{uR, uA, uM} f
    let eF : E.functor ⋙ T.B ≅ F ⋙ S.functor :=
      (E.toAdjunction.comp adj').leftAdjointUniq ((adj.comp S.toAdjunction).ofNatIsoRight δ)
    let HA := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} A)
    let dA := derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A
    let W := (derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj
      (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)
    let M := F.obj W
    let K₀ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L
    let X₃ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L))
    ∀ (J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ)
      [J.IsKInjective] (n : X₃ ⟶ J) [QuasiIso n],
    letI : IsIso (T.alphaB.app K₀) :=
      CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat f'
        T.B T.alphaB K₀
        (_root_.DCAG.DerivedHom.BaseChange.kFlat_scalarLift.{uR, max uR uA uM} R L hL)
    let eX := _root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uR, max uR uA uM} R L
    let eY := _root_.DCAG.DerivedHom.BaseChange.tensorKFlatKInjectiveLift.{uR, uA, uM} f F
      comparison K L hK hL J n
    ∃ e, IsTensorBaseChangeIso.{uR, uA, max uR uA uM} f K L e ∧
      E.functor.map (adj.unit.app (DerivedCategory.Q.obj K) ≫
                U.map ((dA.homEquiv (F.obj (DerivedCategory.Q.obj K))
                    (F.obj (DerivedCategory.Q.obj L)) M).symm
                  (tensorBaseChangeMor.{uR, uA, uM} f F comparison D
                    (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)))) ≫
              (E.functor.map (δ.hom.app (HA.obj
                      (Opposite.op (S.functor.obj (F.obj (DerivedCategory.Q.obj L))),
                        S.functor.obj M))) ≫
                  E.counitIso.hom.app (V.obj (HA.obj
                    (Opposite.op (S.functor.obj (F.obj (DerivedCategory.Q.obj L))),
                      S.functor.obj M)))) ≫
                V.map (HA.map (CategoryTheory.Prod.mkHom
                      (eF.hom.app (DerivedCategory.Q.obj L)).op (𝟙 (S.functor.obj M)))) ≫
                  (_root_.DCAG.DerivedHom.BaseChange.homRestrictTarget f' T.B).map
                      (CategoryTheory.Prod.mkHom eX.inv.op eY.hom) ≫
                    V.map (_root_.DCAG.DerivedHom.BaseChange.homModelIso
                        ((CochainComplex.extendScalarsLarge.{max uR uA uM, max uR uA uM,
                          max uR uA uM} f').obj K₀) J (asIso (T.alphaB.app K₀))
                        (Iso.refl (DerivedCategory.Q.obj J))).hom ≫
                      ((ModuleCat.restrictScalars.{max uR uA uM}
                            f').mapDerivedCategoryFactors.app
                        (CochainComplex.HomComplexR (ULift.{max uR uA uM} A)
                          ((CochainComplex.extendScalarsLarge.{max uR uA uM, max uR uA uM,
                            max uR uA uM} f').obj K₀) J)).hom =
          (_root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uR, max uR uA uM} R K).hom ≫
            DerivedCategory.Q.map
              (((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').mapHomologicalComplex
                (ComplexShape.up ℤ)).unit.app _ ≫
              (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM,
                max uR uA uM} f').map (liftedTensorTranspose.{uR, uA, uM} f K L e n)) := by
  intro f' adj E S U V T adj' δ eF HA dA W M K₀ X₃ J _ n _ eX eY
  obtain ⟨hFL, e, he, h1⟩ :=
    tensorBaseChangeMor_transpose_eq_q_obj.{uR, uA, uM} f D F comparison K L hK hL
  obtain ⟨c₀, hc₀⟩ :=
    _root_.DCAG.DerivedHom.BaseChange.exists_scalarLiftExtendComparison.{uR, uA, uM} f L
  have h2 :=
    _root_.DCAG.DerivedHom.BaseChange.derivedExtensionScalarsLiftIso_hom_app_of_kFlat.{uR,
      uA, uM} f L hL F comparison c₀ hc₀
  obtain rfl := _root_.DCAG.DerivedHom.BaseChange.eq_extendScalarsLiftChainIso.{uR, uA, uM} f L
    c₀ hc₀
  have hm := valuedTranspose_comp_eq_comparison_comp_Q_map.{uR, uA, uM} f F comparison K L hK hL
    J n hFL e
  have hpre := _root_.DCAG.DerivedHom.BaseChange.prefix_eq_scalarLiftQObjIso_comp_Q_map.{uR, uA,
    uM} f F comparison K ((isKFlat_iff_kFlat.{uR, max uR uA uM} K).mp hK) _ _ _ _ _ _
    (map_comp₃_comp V _ _ _ _) hm
  refine ⟨e, he, (congrArg₂ (fun x y ↦ E.functor.map
    (adj.unit.app (DerivedCategory.Q.obj K) ≫ U.map x) ≫ _ ≫ V.map (HA.map
      (CategoryTheory.Prod.mkHom (Quiver.Hom.op y) (𝟙 _))) ≫ _) h1 h2).trans ?_⟩
  refine hpre.trans ?_
  exact congrArg (fun z ↦ _ ≫ DerivedCategory.Q.map z)
    (map_unit_comp_scalarRestrictionChainComparison.{uR, uA, uM} f K _)

include hF in
/-- Let `K` and `L` be K-flat complexes. The base change morphism of `K ⊗ᴸ L` that comes from the
tensor product of complexes is the one that comes from the adjunctions. -/
theorem tensorBaseChangeMor_eq_derivedTensorBaseChange_of_kFlat
    (D : TotalDerivedExtensionScalars.{uR, max uR uA uM, uA, max uR uA uM + 1,
      max uR uA uM + 1} f)
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    tensorBaseChangeMor.{uR, uA, uM} f F comparison D (DerivedCategory.Q.obj K)
        (DerivedCategory.Q.obj L) =
      derivedTensorBaseChange.{uR, uA, uM} f F comparison (DerivedCategory.Q.obj K)
        (DerivedCategory.Q.obj L) := by
  let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
    (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
  obtain ⟨J, n, hn, hJ⟩ := CochainComplex.exists_quasiIso_isKInjective
    (((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L)))
  obtain ⟨I, q, hq, hI⟩ := CochainComplex.exists_quasiIso_isKInjective
    ((CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM} f').obj J)
  refine tensorBaseChangeMor_eq_of_degreewise_unit.{uR, uA, uM} f F comparison D K L hK hL
    J I q n fun w ha ↦ ?_
  obtain ⟨e, he, hpre⟩ := exists_tensorBaseChangeMor_prefix_eq.{uR, uA, uM} f F comparison D K L
    hK hL J n
  obtain ⟨t, hw, hunc⟩ := exists_transpose_uncurry_eq.{uR, uA, uM} f K L he q w
  have hQw := (cancel_epi (_root_.DCAG.DerivedHom.BaseChange.scalarLiftQObjIso.{uR,
    max uR uA uM} R K).hom).1 (ha.symm.trans hpre)
  refine unitSide_degreewise.{uR, uA, uM} f F comparison K L hK hL J I q n _ ?_
  refine (congrArg DerivedCategory.Q.map hunc).trans ?_
  subst hw
  have hU := Q_map_uncurry_eq_of_unit_comp_eq.{uR, uA, uM} f K L hK hL J t _ hQw
  have h1 : DerivedCategory.Q.map (transportedMonoidalInvTail.{uR, uA, uM} f K L e ≫
      DerivedInternalHom.Model.uncurry t) = DerivedCategory.Q.map n :=
    (DerivedCategory.Q.map_comp _ _).trans ((congrArg (_ ≫ ·) hU).trans
      ((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map
        (transportedMonoidalInvTail_comp_uncurry_liftedTensorTranspose.{uR, uA, uM} f K L e n))))
  have h2 := _root_.DCAG.DerivedHom.BaseChange.map_congr_of_factors DerivedCategory.Q
    DerivedCategory.Q _ (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategoryFactors _ _ h1
  exact _root_.DCAG.DerivedHom.BaseChange.map_comp_congr_middle DerivedCategory.Q _ _ _ _ q h2

end Dualizing

end
