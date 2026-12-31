/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/FullSubcategoryEnvelope.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories

/-!
# Triangulated envelopes in a triangulated subcategory

Let `P` be a triangulated subcategory of `C` with inclusion `ι`, and let `Q` be a property of
objects of `P`. The stages of the triangulated envelope of `Q` in `P` are those of the envelope of
`ι(Q)` in `C`, restricted to `P`.

## Main definitions

* `CategoryTheory.ObjectProperty.ιProdIso`: the inclusion preserves binary products.

## Main results

* `CategoryTheory.ObjectProperty.extensionProductIter_map_ι_le`: the `n`-fold extensions of finite
  sums of shifts of objects of `ι(Q)` are images of those of `Q`.
* `CategoryTheory.ObjectProperty.triangEnvelopeIter_of_triangEnvelopeIter_map_ι`: if `ι(X)` lies in
  the `n`-th stage of the envelope of `ι(Q)`, then `X` lies in the `n`-th stage of the envelope of
  `Q`.

## References

* [Stacks Project, Tag 0FZ6](https://stacks.math.columbia.edu/tag/0FZ6)
* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- The inclusion of the subcategory preserves binary products. -/
noncomputable def ιProdIso (Y₁ Y₂ : P.FullSubcategory) :
    P.ι.obj (Y₁ ⨯ Y₂) ≅ P.ι.obj Y₁ ⨯ P.ι.obj Y₂ :=
  PreservesLimitPair.iso P.ι Y₁ Y₂

/-- The finite sums of shifts of objects of `ι(Q)` are images of finite sums of shifts of objects of
`Q`. -/
theorem binaryProductsClosure_shiftClosure_map_ι_le (Q : ObjectProperty P.FullSubcategory) :
    ((Q.map P.ι).shiftClosure ℤ).binaryProductsClosure ≤
      ((Q.shiftClosure ℤ).binaryProductsClosure.map P.ι) := by
  have : ((Q.shiftClosure ℤ).binaryProductsClosure.map P.ι).IsClosedUnderBinaryProducts :=
    isClosedUnderBinaryProducts_of_prop_prod _ (by
      rintro Z₁ Z₂ ⟨Y₁, hY₁, ⟨e₁⟩⟩ ⟨Y₂, hY₂, ⟨e₂⟩⟩
      exact ⟨Y₁ ⨯ Y₂, (Q.shiftClosure ℤ).binaryProductsClosure.prop_prod _ _ hY₁ hY₂,
        ⟨ιProdIso P Y₁ Y₂ ≪≫ prod.mapIso e₁ e₂⟩⟩)
  refine limitsClosure_le ?_
  rintro Z ⟨W, a, e, ⟨Y, hY, ⟨e'⟩⟩⟩
  exact ⟨Y⟦a⟧, le_limitsClosure _ _ _ ⟨Y, a, Iso.refl _, hY⟩,
    ⟨(P.ι.commShiftIso a).app Y ≪≫ (shiftFunctor C a).mapIso e' ≪≫ e.symm⟩⟩

/-- The `n`-fold extensions of finite sums of shifts of objects of `ι(Q)` are images of those of
`Q`. -/
theorem extensionProductIter_map_ι_le (Q : ObjectProperty P.FullSubcategory) (n : ℕ) :
    ((Q.map P.ι).shiftClosure ℤ).binaryProductsClosure.extensionProductIter n ≤
      (((Q.shiftClosure ℤ).binaryProductsClosure.extensionProductIter n).map P.ι) := by
  induction n with
  | zero => exact binaryProductsClosure_shiftClosure_map_ι_le P Q
  | succ n ih =>
    rw [extensionProductIter_succ, extensionProductIter_succ]
    rintro Z ⟨Y₁, Y₃, f, g, h, hT, hY₁, hY₃⟩
    obtain ⟨Y₁', hY₁', ⟨e₁⟩⟩ := binaryProductsClosure_shiftClosure_map_ι_le P Q Y₁ hY₁
    obtain ⟨Y₃', hY₃', ⟨e₃⟩⟩ := ih Y₃ hY₃
    obtain ⟨h', hh'⟩ := P.ι.map_surjective (e₃.hom ≫ h ≫ e₁.inv⟦(1 : ℤ)⟧' ≫
      (P.ι.commShiftIso (1 : ℤ)).inv.app Y₁')
    obtain ⟨Y₂', f', g', H⟩ := distinguished_cocone_triangle₂ h'
    refine ⟨Y₂', ⟨Y₁', Y₃', f', g', h', H, hY₁', hY₃'⟩, ⟨?_⟩⟩
    exact Triangle.π₂.mapIso (isoTriangleOfIso₁₃ _ (Triangle.mk f g h)
      (P.ι.map_distinguished _ H) hT e₁ e₃ (by
        change (P.ι.map h' ≫ (P.ι.commShiftIso (1 : ℤ)).hom.app Y₁') ≫ e₁.hom⟦(1 : ℤ)⟧' =
          e₃.hom ≫ h
        rw [hh']
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
          Functor.map_id, Category.comp_id]))

/-- If `ι(X)` lies in the `n`-th stage of the triangulated envelope of `ι(Q)`, then `X` lies in the
`n`-th stage of the one of `Q`. -/
theorem triangEnvelopeIter_of_triangEnvelopeIter_map_ι (Q : ObjectProperty P.FullSubcategory)
    (n : ℕ) {X : P.FullSubcategory} (hX : (Q.map P.ι).triangEnvelopeIter n (P.ι.obj X)) :
    Q.triangEnvelopeIter n X := by
  rw [triangEnvelopeIter, retractClosure_extensionProductIter_retractClosure] at hX ⊢
  obtain ⟨Z, hZ, ⟨r⟩⟩ := hX
  obtain ⟨Z', hZ', ⟨e⟩⟩ := extensionProductIter_map_ι_le P Q n Z hZ
  refine ⟨Z', hZ', ⟨⟨P.fullyFaithfulι.preimage (r.i ≫ e.inv),
    P.fullyFaithfulι.preimage (e.hom ≫ r.r), P.ι.map_injective ?_⟩⟩⟩
  simp [r.retract]

end CategoryTheory.ObjectProperty
