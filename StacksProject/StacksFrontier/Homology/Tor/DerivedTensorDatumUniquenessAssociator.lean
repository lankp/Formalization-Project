/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.Homology.Tor.DerivedTensorDatumUniqueness
public import StacksFrontier.Homology.Tor.ModuleKFlatResolutions

/-!
# The comparison of two derived tensor product data over a ring and the associator

Let `R` be a commutative ring and `T`, `T'` two derived tensor product data on `D(R)`
(`CochainComplex.DerivedTensor.DerivedTensorProduct`, Stacks 064M), identified by the unique
natural isomorphism `tensorIso T T'` of their bifunctors carrying the K-flat comparisons of the
one to those of the other.  Each datum has its canonical associator
`CochainComplex.DerivedTensor.derivedAssociatorIso`, determined by being the ordinary associator
of total tensor products on K-flat representatives (`derivedAssociatorIso_comparison`).  This
file proves that `tensorIso` carries the one associator to the other: on K-flat complexes this is
the two comparison laws, and it extends to all objects of `D(R)` by naturality, every object
being the image of a K-flat complex (Stacks 06Y4).

## Main results

* `tensorIso_hom_app_app_comp_derivedAssociatorIso`, in
  `CochainComplex.DerivedTensor.DerivedTensorProduct`: **the comparison is compatible with the
  associators.**

## References

* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
* [Stacks Project, Tag 0BYJ](https://stacks.math.columbia.edu/tag/0BYJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor.DerivedTensorProduct

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]



/-- The compatibility of the comparison with the associators, at images of K-flat complexes. -/
private theorem associator_square_kFlat (T T' : DerivedTensorProduct R)
    (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) (hL : L.KFlat) (hM : M.KFlat) :
    ((tensorIso T T').hom.app ((T.tensor.obj (DerivedCategory.Q.obj K)).obj
        (DerivedCategory.Q.obj L))).app (DerivedCategory.Q.obj M) ≫
        (T'.tensor.map (((tensorIso T T').hom.app (DerivedCategory.Q.obj K)).app
          (DerivedCategory.Q.obj L))).app (DerivedCategory.Q.obj M) ≫
        (derivedAssociatorIso T' (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
          (DerivedCategory.Q.obj M)).hom =
      (derivedAssociatorIso T (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
          (DerivedCategory.Q.obj M)).hom ≫
        ((tensorIso T T').hom.app (DerivedCategory.Q.obj K)).app
          ((T.tensor.obj (DerivedCategory.Q.obj L)).obj (DerivedCategory.Q.obj M)) ≫
        (T'.tensor.obj (DerivedCategory.Q.obj K)).map
          (((tensorIso T T').hom.app (DerivedCategory.Q.obj L)).app (DerivedCategory.Q.obj M)) := by
  have hLM := CochainComplex.KFlat.tensor R L M hL hM
  rw [← cancel_mono ((T'.tensor.obj (DerivedCategory.Q.obj K)).map (T'.comparison L M hL hM).hom ≫
    (T'.comparison K (L ⊗ M) hK hLM).hom)]
  have hT' := derivedAssociatorIso_comparison T' K L M hK hL hM
  have hT := derivedAssociatorIso_comparison T K L M hK hL hM
  have e₁ : (T'.tensor.map (((tensorIso T T').hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L))).app (DerivedCategory.Q.obj M) ≫
      (T'.tensor.map (T'.comparison K L hK hL).hom).app (DerivedCategory.Q.obj M) =
      (T'.tensor.map (T.comparison K L hK hL).hom).app (DerivedCategory.Q.obj M) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, tensorIso_hom_app_app_comp_comparison]
  have e₂ : (T'.tensor.obj (DerivedCategory.Q.obj K)).map
        (((tensorIso T T').hom.app (DerivedCategory.Q.obj L)).app (DerivedCategory.Q.obj M)) ≫
      (T'.tensor.obj (DerivedCategory.Q.obj K)).map (T'.comparison L M hL hM).hom =
      (T'.tensor.obj (DerivedCategory.Q.obj K)).map (T.comparison L M hL hM).hom := by
    rw [← Functor.map_comp, tensorIso_hom_app_app_comp_comparison]
  simp only [Category.assoc]
  rw [hT', reassoc_of% e₁, reassoc_of% e₂, ← NatTrans.naturality_app_assoc,
    tensorIso_hom_app_app_comp_comparison_assoc, ← NatTrans.naturality_assoc,
    tensorIso_hom_app_app_comp_comparison, hT]

/-- For a natural transformation and an isomorphism of objects, the component at the target is the
component at the source conjugated by the isomorphism. -/
private theorem app_eq_map_inv_comp_app_comp_map {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (α : F ⟶ G) {X Y : A} (e : X ≅ Y) :
    α.app Y = F.map e.inv ≫ α.app X ≫ G.map e.hom := by
  rw [← α.naturality, ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]

private theorem uncurry₃_map_app {A B C E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* E] {F G : A ⥤ B ⥤ C ⥤ E} (τ : F ⟶ G) (X : A) (Y : B) (Z : C) :
    (Functor.uncurry₃.map τ).app (X, Y, Z) = ((τ.app X).app Y).app Z :=
  rfl

/-- **The comparison of two data carries the associator of the first to that of the second**:
the threefold square relating `(X ⊗^L Y) ⊗^L Z ≅ X ⊗^L (Y ⊗^L Z)` for the two derived tensor
products, `CochainComplex.DerivedTensor.derivedAssociatorIso`, through `tensorIso`, commutes. -/
theorem tensorIso_hom_app_app_comp_derivedAssociatorIso (T T' : DerivedTensorProduct R)
    (X Y Z : DerivedCategory (ModuleCat.{u} R)) :
    ((tensorIso T T').hom.app ((T.tensor.obj X).obj Y)).app Z ≫
        (T'.tensor.map (((tensorIso T T').hom.app X).app Y)).app Z ≫
        (derivedAssociatorIso T' X Y Z).hom =
      (derivedAssociatorIso T X Y Z).hom ≫
        ((tensorIso T T').hom.app X).app ((T.tensor.obj Y).obj Z) ≫
        (T'.tensor.obj X).map (((tensorIso T T').hom.app Y).app Z) := by
  let θ₁₂ : bifunctorComp₁₂ T.tensor T.tensor ⟶ bifunctorComp₁₂ T'.tensor T'.tensor :=
    (bifunctorComp₁₂Functor.map (tensorIso T T').hom).app T.tensor ≫
      (bifunctorComp₁₂Functor.obj T'.tensor).map (tensorIso T T').hom
  let θ₂₃ : bifunctorComp₂₃ T.tensor T.tensor ⟶ bifunctorComp₂₃ T'.tensor T'.tensor :=
    (bifunctorComp₂₃Functor.map (tensorIso T T').hom).app T.tensor ≫
      (bifunctorComp₂₃Functor.obj T'.tensor).map (tensorIso T T').hom
  have h₁₂ : ∀ X Y Z, ((θ₁₂.app X).app Y).app Z =
      ((tensorIso T T').hom.app ((T.tensor.obj X).obj Y)).app Z ≫
        (T'.tensor.map (((tensorIso T T').hom.app X).app Y)).app Z := fun X Y Z ↦ by
    simp [θ₁₂, bifunctorComp₁₂Functor, bifunctorComp₁₂FunctorMap, bifunctorComp₁₂FunctorObj]
  have h₂₃ : ∀ X Y Z, ((θ₂₃.app X).app Y).app Z =
      ((tensorIso T T').hom.app X).app ((T.tensor.obj Y).obj Z) ≫
        (T'.tensor.obj X).map (((tensorIso T T').hom.app Y).app Z) := fun X Y Z ↦ by
    simp [θ₂₃, bifunctorComp₂₃Functor, bifunctorComp₂₃FunctorMap, bifunctorComp₂₃FunctorObj]
  let α := Functor.uncurry₃.map θ₁₂ ≫ (derivedAssociator T').hom
  let β := (derivedAssociator T).hom ≫ Functor.uncurry₃.map θ₂₃
  have hαβ : ∀ W, α.app W = β.app W := by
    rintro ⟨X, Y, Z⟩
    obtain ⟨K, p, hK, hp⟩ :=
      OneSided.exists_kFlat_quasiIso (R := R) (DerivedCategory.Q.objPreimage X)
    obtain ⟨L, q, hL, hq⟩ :=
      OneSided.exists_kFlat_quasiIso (R := R) (DerivedCategory.Q.objPreimage Y)
    obtain ⟨M, r, hM, hr⟩ :=
      OneSided.exists_kFlat_quasiIso (R := R) (DerivedCategory.Q.objPreimage Z)
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ r).2 hr
    let e : (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L, DerivedCategory.Q.obj M) ≅
        (X, Y, Z) :=
      Iso.prod (asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X)
        (Iso.prod (asIso (DerivedCategory.Q.map q) ≪≫ DerivedCategory.Q.objObjPreimageIso Y)
          (asIso (DerivedCategory.Q.map r) ≪≫ DerivedCategory.Q.objObjPreimageIso Z))
    rw [app_eq_map_inv_comp_app_comp_map α e, app_eq_map_inv_comp_app_comp_map β e]
    congr 2
    simp only [α, β, NatTrans.comp_app]
    rw [uncurry₃_map_app, uncurry₃_map_app, h₁₂, h₂₃, Category.assoc]
    exact associator_square_kFlat T T' K L M hK hL hM
  have h := hαβ (X, Y, Z)
  simp only [α, β, NatTrans.comp_app] at h
  rw [uncurry₃_map_app, uncurry₃_map_app, h₁₂, h₂₃, Category.assoc] at h
  exact h

end CochainComplex.DerivedTensor.DerivedTensorProduct

end
