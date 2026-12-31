/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeCanonicalValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent

/-!
# The isomorphism of [stacks 068I] at a pair of K-flat complexes

The isomorphism `F X ⊗ᴸ_A F Y ≅ F (X ⊗ᴸ_R Y)` of [stacks 068I], for a model `F` of derived extension
of scalars, is computed at a pair of K-flat complexes.

## Main results

* `Dualizing.derivedHomAdjunctionTensorNatIsoGeneral_hom_app_comp_derivedTensor_comparison` and
  `Dualizing.derivedHomAdjunctionTensorNatIsoGeneral_inv_app_comp_comparison`: the bifunctorial
  comparison of the two derived tensor products carries the K-flat comparison of the
  `CochainComplex.DerivedTensor.DerivedTensorProductGeneral` datum of [stacks 068I] to the K-flat
  comparison `CochainComplex.DerivedTensor.derivedTensorComparison` of the [stacks 0A63] bundle,
  and back.
* `Dualizing.canonicalTensorBaseChangeNatIso_hom_app_q_obj`: the value of the [stacks 068I]
  candidate at a pair of localizations of K-flat complexes, in the vocabulary of [stacks 0A63].
* `Dualizing.tensorBaseChangeMor_comp_eq_q_obj`: the same for `Dualizing.tensorBaseChangeMor`,
  the candidate at an arbitrary left derived model `F`, expressed in the comparison `comparison`
  of `F` itself.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0795](https://stacks.math.columbia.edu/tag/0795)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace Dualizing

attribute [local instance] extendScalarsAdditiveOfRingHom

section Bifunctor

universe u v

/-- The bifunctorial comparison of the two derived tensor products carries the K-flat comparison
of [stacks 068I]'s datum to the K-flat comparison of the [stacks 0A63] bundle.  At a pair of
K-flat complexes, `Dualizing.derivedHomAdjunctionTensorNatIsoGeneral` followed by
`CochainComplex.DerivedTensor.derivedTensorComparison` is
`CochainComplex.DerivedTensor.DerivedTensorProductGeneral.comparison`. -/
theorem derivedHomAdjunctionTensorNatIsoGeneral_hom_app_comp_derivedTensor_comparison
    (A : Type u) [CommRing A] (K L : CochainComplex (ModuleCat.{max u v} A) ℤ)
    (hK : IsKFlat.{u, v} K) (hL : IsKFlat.{u, v} L) :
    (derivedHomAdjunctionTensorNatIsoGeneral.{u, v} A).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        (derivedTensorComparison.{u, v} A K L hL).hom =
      ((canonicalDerivedTensorProductGeneral.{u, v} A).comparison K L hK hL).hom := by
  rw [derivedHomAdjunctionTensorNatIsoGeneral_hom_app_kFlat.{u, v} K L hK hL]
  dsimp only [kFlatDerivedTensorIsoGeneral, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The transport of the [stacks 068I] characterization into the vocabulary of [stacks 0A63].
The inverse of the bifunctorial comparison
`Dualizing.derivedHomAdjunctionTensorNatIsoGeneral`, followed by the K-flat comparison of the
`CochainComplex.DerivedTensor.DerivedTensorProductGeneral` datum that [stacks 068I] is stated
for, is the K-flat comparison
`CochainComplex.DerivedTensor.derivedTensorComparison` of the [stacks 0A63] bundle. -/
theorem derivedHomAdjunctionTensorNatIsoGeneral_inv_app_comp_comparison
    (A : Type u) [CommRing A] (K L : CochainComplex (ModuleCat.{max u v} A) ℤ)
    (hK : IsKFlat.{u, v} K) (hL : IsKFlat.{u, v} L) :
    (derivedHomAdjunctionTensorNatIsoGeneral.{u, v} A).inv.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        ((canonicalDerivedTensorProductGeneral.{u, v} A).comparison K L hK hL).hom =
      (derivedTensorComparison.{u, v} A K L hL).hom := by
  rw [← derivedHomAdjunctionTensorNatIsoGeneral_hom_app_comp_derivedTensor_comparison.{u, v}
      A K L hK hL, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- Naturality of the inverse of the bifunctorial comparison, in both variables at once. -/
private theorem tensor_map_comp_derivedHomAdjunctionTensorNatIsoGeneral_inv_app
    (A : Type u) [CommRing A] {X X' Y Y' : DerivedCategory (ModuleCat.{max u v} A)}
    (a : X ⟶ X') (b : Y ⟶ Y') :
    (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).tensor.map
          (CategoryTheory.Prod.mkHom a b : (X, Y) ⟶ (X', Y')) ≫
        (derivedHomAdjunctionTensorNatIsoGeneral.{u, v} A).inv.app (X', Y') =
      (derivedHomAdjunctionTensorNatIsoGeneral.{u, v} A).inv.app (X, Y) ≫
        ((canonicalDerivedTensorProductGeneral.{u, v} A).tensor.map a).app Y ≫
          ((canonicalDerivedTensorProductGeneral.{u, v} A).tensor.obj X').map b :=
  (derivedHomAdjunctionTensorNatIsoGeneral.{u, v} A).inv.naturality _

end Bifunctor

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (D : TotalDerivedExtensionScalars.{uR, max uR uA uM, uA} f)

/-- The [stacks 068I] candidate at a pair of localizations of K-flat complexes.  The component
of `Dualizing.canonicalTensorBaseChangeNatIso` at `(Q K, Q L)`, followed by the two invertible
factors that compare `K ⊗ᴸ_R L` with the total tensor complex and its base change with the
degreewise one, is the [stacks 0A63] tensor of the two model comparisons followed by the K-flat
comparison over `A` and a chain isomorphism `e` satisfying
`CochainComplex.DerivedTensor.IsTensorBaseChangeIso`, the ordinary tensor base-change
isomorphism of total complexes. -/
theorem canonicalTensorBaseChangeNatIso_hom_app_q_obj
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    ∃ (hFL : IsKFlat.{uA, max uR uA uM}
          ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L))
        (e : tensorComplex.{uA, max uR uA uM}
            ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
            ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) ≅
          (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
            (tensorComplex.{uR, max uR uA uM} K L)),
      IsTensorBaseChangeIso.{uR, uA, max uR uA uM} f K L e ∧
        (canonicalTensorBaseChangeNatIso.{uR, uA, uM} f D).hom.app
              (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
            D.functor.map (derivedTensorComparison.{uR, max uR uA uM} R K L hL).hom ≫
            D.comparison.app (tensorComplex.{uR, max uR uA uM} K L) =
          (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uA, max uR uA uM,
                max uR uA uM + 1} A).tensor.map
              ((CategoryTheory.Prod.mkHom (D.comparison.app K) (D.comparison.app L) :
                  ((D.functor.obj (DerivedCategory.Q.obj K),
                      D.functor.obj (DerivedCategory.Q.obj L)) :
                    DerivedCategory (ModuleCat.{max uR uA uM} A) ×
                      DerivedCategory (ModuleCat.{max uR uA uM} A)) ⟶
                  (DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA,
                      max uR uA uM} f).obj K),
                    DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA,
                      max uR uA uM} f).obj L)))) ≫
            (derivedTensorComparison.{uA, max uR uA uM} A
                ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
                ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) hFL).hom ≫
            DerivedCategory.Q.map e.hom := by
  obtain ⟨hFK, hFL, e, he, hc⟩ :=
    (derivedExtensionScalarsTensorIso.{uR, uA, max uR uA uM} f
      (canonicalDerivedTensorProductGeneral.{uR, max uR uA uM} R)
      (canonicalDerivedTensorProductGeneral.{uA, max uR uA uM} A) D).comparison K L hK hL
  refine ⟨hFL, e, he, ?_⟩
  have hR := derivedHomAdjunctionTensorNatIsoGeneral_hom_app_comp_derivedTensor_comparison.{uR,
    max uR uA uM} R K L hK hL
  have hAinv := derivedHomAdjunctionTensorNatIsoGeneral_inv_app_comp_comparison.{uA,
    max uR uA uM} A ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
    ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) hFK hFL
  have hnat := tensor_map_comp_derivedHomAdjunctionTensorNatIsoGeneral_inv_app.{uA, max uR uA uM} A
    (X' := DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K))
    (Y' := DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L))
    (D.comparison.app K) (D.comparison.app L)
  dsimp only [canonicalTensorBaseChangeNatIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  dsimp only [Functor.prod_obj]
  simp only [Category.assoc]
  rw [← D.functor.map_comp_assoc, hR, ← hc, ← reassoc_of% hAinv]
  exact ((reassoc_of% hnat) _).symm

variable (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

include hF in
/-- The comparison of the two models of derived extension of scalars carries the comparison map of
the one to that of the other. -/
private theorem extensionModelIso_inv_app_comp_comparison
    (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    (extensionModelIso.{uR, uA, uM} f F comparison D).inv.app (DerivedCategory.Q.obj X) ≫
      D.comparison.app X = comparison.app X := by
  rw [← extensionModelIso_hom_app_comp_comparison.{uR, uA, uM} f F comparison D X]
  exact Iso.inv_hom_id_app_assoc _ _ _

include hF in
/-- The [stacks 068I] candidate for an arbitrary left derived model, at a pair of localizations
of K-flat complexes.  The candidate `Dualizing.tensorBaseChangeMor` at `(Q K, Q L)`, followed by
the two invertible factors comparing `K ⊗ᴸ_R L` with the total tensor complex and its base change
with the degreewise one, is the [stacks 0A63] tensor of two components of `comparison`, followed by
the K-flat comparison of [stacks 0A63] over `A` and the ordinary tensor base-change isomorphism of
total complexes. -/
theorem tensorBaseChangeMor_comp_eq_q_obj
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    ∃ (hFL : IsKFlat.{uA, max uR uA uM}
          ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L))
        (e : tensorComplex.{uA, max uR uA uM}
            ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
            ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) ≅
          (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
            (tensorComplex.{uR, max uR uA uM} K L)),
      IsTensorBaseChangeIso.{uR, uA, max uR uA uM} f K L e ∧
        tensorBaseChangeMor.{uR, uA, uM} f F comparison D (DerivedCategory.Q.obj K)
              (DerivedCategory.Q.obj L) ≫
            F.map (derivedTensorComparison.{uR, max uR uA uM} R K L hL).hom ≫
            comparison.app (tensorComplex.{uR, max uR uA uM} K L) =
          (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uA, max uR uA uM,
                max uR uA uM + 1} A).tensor.map
              ((CategoryTheory.Prod.mkHom (comparison.app K) (comparison.app L) :
                  ((F.obj (DerivedCategory.Q.obj K), F.obj (DerivedCategory.Q.obj L)) :
                    DerivedCategory (ModuleCat.{max uR uA uM} A) ×
                      DerivedCategory (ModuleCat.{max uR uA uM} A)) ⟶
                  (DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA,
                      max uR uA uM} f).obj K),
                    DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA,
                      max uR uA uM} f).obj L)))) ≫
            (derivedTensorComparison.{uA, max uR uA uM} A
                ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
                ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) hFL).hom ≫
            DerivedCategory.Q.map e.hom := by
  obtain ⟨hFL, e, he, hcan⟩ :=
    canonicalTensorBaseChangeNatIso_hom_app_q_obj.{uR, uA, uM} f D K L hK hL
  refine ⟨hFL, e, he, ?_⟩
  have key := (congrArg (_ ≫ D.functor.map (derivedTensorComparison.{uR, max uR uA uM} R K L
    hL).hom ≫ ·) (extensionModelIso_hom_app_comp_comparison.{uR, uA, uM} f F comparison D
      (tensorComplex.{uR, max uR uA uM} K L))).trans hcan
  dsimp only [tensorBaseChangeMor, tensorBaseChangeNatIso, Iso.trans_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom]
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  simp only [Category.assoc]
  rw [← reassoc_of% ((extensionModelIso.{uR, uA, uM} f F comparison D).hom.naturality
      (derivedTensorComparison.{uR, max uR uA uM} R K L hL).hom), key]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫
    (derivedTensorComparison.{uA, max uR uA uM} A
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) hFL).hom ≫
      DerivedCategory.Q.map e.hom) ((Functor.map_comp _ _ _).symm.trans ?_))
  exact congrArg _ (congrArg₂ Prod.mk
    (extensionModelIso_inv_app_comp_comparison.{uR, uA, uM} f D F comparison K)
    (extensionModelIso_inv_app_comp_comparison.{uR, uA, uM} f D F comparison L))

end Dualizing
