/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.InterfaceDerivedTensorComparisonGeneral

/-!
# A derived tensor product datum is unique up to a unique isomorphism

Let `(C, O)` be a ringed site whose objects live in a universe `c` and whose morphisms and
sections live in the universe `u` of the sheaf of rings. A derived tensor product datum
`Stacks.SheafOfModules.DerivedTensorProduct` (Stacks 06YU) is a bifunctor on `D(O)` together with
the canonical map `toTensor K L : K ⊗^L L ⟶ Tot(K ⊗_O L)` of Stacks 0FPH, natural in both
complexes and invertible as soon as one of them is K-flat. As for a derived functor, the
bifunctor is determined only together with its canonical map, and then up to a unique
isomorphism.

For two data `T` and `T'` there is a natural isomorphism `T.tensor ≅ T'.tensor` carrying
`T.toTensor` to `T'.toTensor`, and it is the only natural transformation with that property. So
everything built from a datum by these maps alone is, up to this isomorphism, independent of the
datum.

## Main definitions

* `Stacks.SheafOfModules.DerivedTensorProduct.tensorIso`: the isomorphism `T.tensor ≅ T'.tensor`.

## Main results

* `Stacks.SheafOfModules.DerivedTensorProduct.tensorIso_hom_app_app_comp_toTensor`: it carries
  `T.toTensor` to `T'.toTensor`.
* `Stacks.SheafOfModules.DerivedTensorProduct.eq_tensorIso_hom`: it is the only natural
  transformation that does.
* `Stacks.SheafOfModules.DerivedTensorProduct.tensorIso_hom_app_app`: on K-flat complexes it is
  the comparison of `T` followed by the inverse of the comparison of `T'`.
* `Stacks.SheafOfModules.DerivedTensorProduct.tensorIso_refl`, `tensorIso_trans`,
  `tensorIso_symm`: the comparison of a datum with itself is the identity, comparisons compose,
  and the reverse comparison is the inverse.

## Implementation notes

Both bifunctors are compared with the derived bifunctor of the total tensor product of K-flat
complexes by `Stacks.SheafOfModules.DerivedMonoidalGeneral.interfaceDerivedBifunctorTensorIso`,
and the isomorphism is the composite of the two comparisons. Uniqueness is the uniqueness of
natural transformations out of the localization of the K-flat complexes at the
quasi-isomorphisms, `Stacks.SheafOfModules.DerivedMonoidalGeneral.kFlatComplexQ`. The value on
arbitrary complexes is read through K-flat resolutions, which exist by Stacks 06YF
(`Stacks.SheafOfModules.DerivedMonoidalGeneral.exists_kFlat_resolution`); this is why the site is
a `RingedSite.{c, u, u}`.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
* [Stacks Project, Tag 06YF](https://stacks.math.columbia.edu/tag/06YF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe c u d

namespace Stacks.SheafOfModules.DerivedTensorProduct

open AlgebraicGeometry

variable {X : AlgebraicGeometry.RingedSite.{c, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{c, u, u} X)]

/-- **The comparison of two derived tensor product data**: the natural isomorphism
`T.tensor ≅ T'.tensor` through the derived bifunctor of the total tensor product of K-flat
complexes, with which both are compared by
`Stacks.SheafOfModules.DerivedMonoidalGeneral.interfaceDerivedBifunctorTensorIso`.  It is the
unique natural transformation carrying `T.toTensor` to `T'.toTensor` (`eq_tensorIso_hom`). -/
def tensorIso (T T' : DerivedTensorProduct.{c, u, u, d} X) : T.tensor ≅ T'.tensor :=
  (DerivedMonoidalGeneral.interfaceDerivedBifunctorTensorIso X T).symm ≪≫
    DerivedMonoidalGeneral.interfaceDerivedBifunctorTensorIso X T'

/-- The comparison of a datum with itself is the identity. -/
@[simp]
theorem tensorIso_refl (T : DerivedTensorProduct.{c, u, u, d} X) :
    tensorIso T T = Iso.refl T.tensor :=
  (DerivedMonoidalGeneral.interfaceDerivedBifunctorTensorIso X T).symm_self_id

/-- The comparisons of three data compose. -/
@[simp]
theorem tensorIso_trans (T T' T'' : DerivedTensorProduct.{c, u, u, d} X) :
    tensorIso T T' ≪≫ tensorIso T' T'' = tensorIso T T'' := by
  rw [tensorIso, tensorIso, tensorIso, Iso.trans_assoc, ← Iso.trans_assoc
    (DerivedMonoidalGeneral.interfaceDerivedBifunctorTensorIso X T'), Iso.self_symm_id,
    Iso.refl_trans]

/-- The comparison in the other direction is the inverse comparison. -/
@[simp]
theorem tensorIso_symm (T T' : DerivedTensorProduct.{c, u, u, d} X) :
    (tensorIso T T').symm = tensorIso T' T := by
  rw [tensorIso, tensorIso, Iso.trans_symm, Iso.symm_symm_eq]

/-- Two morphisms out of one object, each a common morphism `x` followed by the inverse of an
isomorphism, the first itself an isomorphism `A`: then `A⁻¹` followed by the second is the one
isomorphism followed by the inverse of the other. -/
private theorem inv_comp_eq_hom_comp_inv_of_eq {D : Type*} [Category D] {Y₀ Y₁ Y₂ Z : D}
    (A : Y₀ ≅ Y₁) {g : Y₀ ⟶ Y₂} {x : Y₀ ⟶ Z} {c₁ : Y₁ ≅ Z} {c₂ : Y₂ ≅ Z}
    (h₁ : A.hom = x ≫ c₁.inv) (h₂ : g = x ≫ c₂.inv) : A.inv ≫ g = c₁.hom ≫ c₂.inv := by
  rw [Iso.inv_comp_eq, h₂, h₁, Category.assoc, Iso.inv_hom_id_assoc]

/-- On a pair of K-flat complexes the comparison of two data is the K-flat comparison
`T.comparison` of the first followed by the inverse of the K-flat comparison of the second. -/
theorem tensorIso_hom_app_app (T T' : DerivedTensorProduct.{c, u, u, d} X)
    (K L : CochainComplex (RingedSite.Modules.{c, u, u} X) ℤ) (hK : IsKFlat X.O K)
    (hL : IsKFlat X.O L) :
    ((tensorIso T T').hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) =
      (T.comparison K L hK hL).hom ≫ (T'.comparison K L hK hL).inv := by
  exact inv_comp_eq_hom_comp_inv_of_eq
    (((DerivedMonoidalGeneral.interfaceDerivedBifunctorTensorIso X T).app
      (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L))
    (DerivedMonoidalGeneral.interfaceDerivedBifunctorTensorIso_hom_app_app X T K L hK hL)
    (DerivedMonoidalGeneral.interfaceDerivedBifunctorTensorIso_hom_app_app X T' K L hK hL)

/-- **The comparison of two data carries the canonical map of the first to that of the second**:
for all complexes `K`, `L`, the map `K ⊗^L L ⟶ Tot(K ⊗_O L)` of `T` is the comparison followed by
the map of `T'`. -/
@[reassoc (attr := simp)]
theorem tensorIso_hom_app_app_comp_toTensor (T T' : DerivedTensorProduct.{c, u, u, d} X)
    (K L : CochainComplex (RingedSite.Modules.{c, u, u} X) ℤ) :
    ((tensorIso T T').hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        T'.toTensor K L =
      T.toTensor K L := by
  obtain ⟨P, p, hP, hp⟩ := DerivedMonoidalGeneral.exists_kFlat_resolution X.O K
  obtain ⟨P', q, hP', hq⟩ := DerivedMonoidalGeneral.exists_kFlat_resolution X.O L
  replace hP : IsKFlat X.O P := hP
  replace hP' : IsKFlat X.O P' := hP'
  have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
  have : IsIso (DerivedCategory.Q.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  have hnat : (T.tensor.map (DerivedCategory.Q.map p)).app (DerivedCategory.Q.obj P') ≫
        (T.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map q) ≫
        ((tensorIso T T').hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) =
      ((tensorIso T T').hom.app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj P') ≫
        (T'.tensor.map (DerivedCategory.Q.map p)).app (DerivedCategory.Q.obj P') ≫
        (T'.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map q) := by
    rw [((tensorIso T T').hom.app _).naturality, ← Category.assoc, ← Category.assoc,
      NatTrans.naturality_app]
  rw [← cancel_epi ((T.tensor.map (DerivedCategory.Q.map p)).app (DerivedCategory.Q.obj P') ≫
      (T.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map q)),
    Category.assoc, Category.assoc, T.toTensor_comp_augmentations p q hP hP', reassoc_of% hnat,
    T'.toTensor_comp_augmentations p q hP hP', tensorIso_hom_app_app T T' P P' hP hP']
  exact (Category.assoc _ _ _).trans
    (congrArg ((T.comparison P P' hP hP').hom ≫ ·) (Iso.inv_hom_id_assoc _ _))

/-- **The comparison of two data is the only natural transformation carrying the canonical map of
the first to that of the second.** -/
theorem eq_tensorIso_hom (T T' : DerivedTensorProduct.{c, u, u, d} X)
    (θ : T.tensor ⟶ T'.tensor)
    (hθ : ∀ K L : CochainComplex (RingedSite.Modules.{c, u, u} X) ℤ,
      (θ.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫ T'.toTensor K L =
        T.toTensor K L) :
    θ = (tensorIso T T').hom :=
  Localization.natTrans₂_ext (DerivedMonoidalGeneral.kFlatComplexQ X.O)
    (DerivedMonoidalGeneral.kFlatComplexQ X.O) (DerivedMonoidalGeneral.kFlatComplexQuasiIso X.O)
    (DerivedMonoidalGeneral.kFlatComplexQuasiIso X.O) fun A B ↦ by
      have hA : IsKFlat X.O A.1 := A.2
      have hB : IsKFlat X.O B.1 := B.2
      have h := hθ A.1 B.1
      rw [T.toTensor_eq_comparison _ _ hA hB, T'.toTensor_eq_comparison _ _ hA hB] at h
      change (θ.app (DerivedCategory.Q.obj A.1)).app (DerivedCategory.Q.obj B.1) =
        ((tensorIso T T').hom.app (DerivedCategory.Q.obj A.1)).app (DerivedCategory.Q.obj B.1)
      rw [tensorIso_hom_app_app T T' A.1 B.1 hA hB, ← h, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]

end Stacks.SheafOfModules.DerivedTensorProduct
