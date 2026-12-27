/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.Triangulated.CompactlyGeneratedEquivalence

/-!
# Generation by invertible objects and by their inverses

Let `C` be a tensor triangulated category with direct sums and compact unit, and let `G i` be
invertible objects with inverses `G' i`. If the `G' i` generate `C` as a localizing subcategory,
then an object receiving only zero morphisms from the shifts of the `G i` is zero. Applied to the
powers of an ample invertible module, this passes from the generation by the negative powers, which
is a consequence of the theorem of Serre, to that by the positive ones.

## Main results

* `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_of_tensorObj_iso_tensorUnit`: the
  statement above.

## References

* [Bal09, Lemmas 5.6 and 7.12]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A compact object with only zero morphisms to the summands has only zero morphisms to a direct
sum. -/
theorem IsCompactObject.eq_zero_of_isColimit {A : C} (hA : IsCompactObject.{w} A) {J : Type w}
    {G : Discrete J ⥤ C} {c : Cocone G} (hc : IsColimit c)
    (h : ∀ (j : J) (f : A ⟶ G.obj ⟨j⟩), f = 0) (f : A ⟶ c.pt) : f = 0 := by
  classical
  obtain ⟨x, rfl⟩ := (bijective_cofanMap A hA _ hc.toCofan).2 f
  have hx : x = 0 := DFinsupp.ext fun j ↦ h j _
  rw [hx, map_zero]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects receiving only zero morphisms from the shifts of a given object. -/
def shiftOrthogonal (A : C) : ObjectProperty C := fun X ↦ ∀ (n : ℤ) (f : A⟦n⟧ ⟶ X), f = 0

/-- In a triangulated full subcategory, there is at most one morphism from an object to a shift of
another one if and only if this holds in the ambient category. -/
theorem ObjectProperty.subsingleton_hom_shift_iff (P : ObjectProperty C) [P.IsTriangulated]
    (X Y : P.FullSubcategory) (n : ℤ) :
    Subsingleton (X ⟶ Y⟦n⟧) ↔ Subsingleton (X.obj ⟶ Y.obj⟦n⟧) :=
  (P.fullyFaithfulι.homEquiv.trans ((P.ι.commShiftIso n).app Y).homToEquiv).subsingleton_congr

/-- In a triangulated full subcategory, an object receives only zero morphisms from a shift of
another one if and only if it does so in the ambient category. -/
theorem ObjectProperty.forall_hom_shift_eq_zero_iff (P : ObjectProperty C) [P.IsTriangulated]
    (X Y : P.FullSubcategory) (n : ℤ) :
    (∀ f : X⟦n⟧ ⟶ Y, f = 0) ↔ ∀ f : X.obj⟦n⟧ ⟶ Y.obj, f = 0 := by
  let e := (P.ι.commShiftIso n).app X
  refine ⟨fun h f ↦ ?_, fun h f ↦ ObjectProperty.hom_ext _ ?_⟩
  · exact (cancel_epi e.hom).1 ((congrArg (fun t ↦ t.hom)
      (h (ObjectProperty.homMk (e.hom ≫ f)))).trans comp_zero.symm)
  · exact (cancel_epi e.inv).1 ((h (e.inv ≫ f.hom)).trans comp_zero.symm)

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- If every morphism from a shift of `A` to `Y` is zero, then so is every morphism from a shift of
`A` to a direct summand `X` of `Y`. -/
theorem shiftOrthogonal_of_retract [HasZeroMorphisms C] {A X Y : C} (r : Retract X Y)
    (h : ∀ (n : ℤ) (f : A⟦n⟧ ⟶ Y), f = 0) (n : ℤ) (f : A⟦n⟧ ⟶ X) : f = 0 := by
  rw [← Category.comp_id f, ← r.retract, ← Category.assoc, h n (f ≫ r.i), zero_comp]

omit [HasZeroObject C] [Pretriangulated C] in
/-- Being right orthogonal to the shifts of `A` is invariant under shifts. -/
theorem shiftOrthogonal_shift {A X : C} (h : shiftOrthogonal A X) (m : ℤ) :
    shiftOrthogonal A (X⟦m⟧) := by
  intro n f
  let e : (A⟦n - m⟧)⟦m⟧ ≅ A⟦n⟧ := ((shiftFunctorAdd' C (n - m) m n (by lia)).app A).symm
  obtain ⟨g, hg⟩ := (shiftFunctor C m).map_surjective (e.hom ≫ f)
  rw [h _ g, Functor.map_zero] at hg
  exact (cancel_epi e.hom).1 (hg.symm.trans comp_zero.symm)

/-- If `A` is compact and `F` is an exact functor which commutes with direct sums, the objects `X`
such that `F(X)` receives only zero morphisms from the shifts of `A` form a localizing subcategory;
so they are all the objects if they include generators. -/
theorem shiftOrthogonal_obj_of_localizingClosure [HasCoproducts.{w} C] {D : Type*}
    [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : D ⥤ C) [F.CommShift ℤ]
    [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {A : C} (hA : IsCompactObject.{w} A)
    {P : ObjectProperty D} (hP : P.localizingClosure.{w} = ⊤)
    (h : ∀ X, P X → shiftOrthogonal A (F.obj X)) (X : D) : shiftOrthogonal A (F.obj X) := by
  have hs {X : D} (hX : shiftOrthogonal A (F.obj X)) (m : ℤ) : shiftOrthogonal A (F.obj (X⟦m⟧)) :=
    shiftOrthogonal_of_retract (.ofIso ((F.commShiftIso m).app X)) (shiftOrthogonal_shift hX m)
  refine (ObjectProperty.eq_top_of_localizingClosure_eq_top
    (Q := (shiftOrthogonal A).inverseImage F) hP h (fun X m hX ↦ hs hX m)
    (fun X Y r hY ↦ shiftOrthogonal_of_retract (r.map F) hY)
    (fun T hT h₁ h₂ n f ↦ ?_) fun J X ⟨p⟩ n f ↦ ?_).ge X trivial
  · obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ (F.map_distinguished T hT) f
      (shiftOrthogonal_shift h₁ 1 n _)
    rw [hy, h₂ n y, zero_comp]
  · exact (isCompactObject_shift hA n).eq_zero_of_isColimit
      (isColimitOfPreserves F p.isColimit) (fun j ↦ p.prop_diag_obj ⟨j⟩ n) f

variable [MonoidalCategory C] [BraidedCategory C]

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [BraidedCategory C] in
/-- The tensor product with an object which has a right inverse is a faithful functor. -/
theorem faithful_tensorRight_of_iso {G G' : C} (e : G ⊗ G' ≅ 𝟙_ C) : (tensorRight G).Faithful :=
  Functor.Faithful.of_comp_iso ((tensorRightTensor G G').symm ≪≫
    (tensoringRight C).mapIso e ≪≫ rightUnitorNatIso C)

variable [∀ X : C, (tensorRight X).CommShift ℤ]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [BraidedCategory C] in
/-- For invertible `G`, with inverse `G'`: an object `X` receives only zero morphisms from the
shifts of `A` if `X ⊗ G` receives only zero morphisms from the shifts of `A ⊗ G`. -/
theorem shiftOrthogonal_of_tensorObj {G G' A X : C} (e : G ⊗ G' ≅ 𝟙_ C)
    [(tensorRight G).PreservesZeroMorphisms]
    (h : shiftOrthogonal (A ⊗ G) (X ⊗ G)) : shiftOrthogonal A X := by
  intro n f
  have := faithful_tensorRight_of_iso e
  refine (tensorRight G).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi (((tensorRight G).commShiftIso n).app A).inv, comp_zero]
  exact h n _

variable [HasCoproducts.{w} C] [∀ X : C, (tensorRight X).IsTriangulated]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]

/-- **Generation by the inverses of invertible generators.** Let `C` be a tensor triangulated
category with compact unit, and `G i`, `G' i` objects with `G i ⊗ G' i ≅ 𝟙`. If the `G' i` generate
`C` as a localizing subcategory, then an object receiving only zero morphisms from the shifts of the
`G i` is zero. -/
theorem ObjectProperty.isWeakTriangulatedGenerator_of_tensorObj_iso_tensorUnit
    (hU : IsCompactObject.{w} (𝟙_ C)) {ι : Type*} (G G' : ι → C) (e : ∀ i, G i ⊗ G' i ≅ 𝟙_ C)
    (hG' : (ObjectProperty.ofObj G').localizingClosure.{w} = ⊤) :
    (ObjectProperty.ofObj G).IsWeakTriangulatedGenerator := by
  intro B hB
  rw [Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff] at hB
  let e' (i : ι) : G' i ⊗ G i ≅ 𝟙_ C := β_ _ _ ≪≫ e i
  -- `𝟙` has only zero morphisms to the shifts of `K ⊗ B`, for every `K`
  have h₁ (K : C) : shiftOrthogonal (𝟙_ C) (K ⊗ B) := by
    refine shiftOrthogonal_obj_of_localizingClosure (tensorRight B) hU hG' ?_ K
    rintro _ ⟨i⟩
    refine shiftOrthogonal_of_tensorObj (e i) ?_
    have hB' : shiftOrthogonal (𝟙_ C ⊗ G i) B := fun n f ↦ by
      rw [← cancel_epi ((shiftFunctor C n).mapIso (λ_ (G i))).inv, comp_zero]
      exact hB i n _
    exact shiftOrthogonal_of_retract (.ofIso (whiskerRightIso (β_ (G' i) B) (G i) ≪≫
      α_ B (G' i) (G i) ≪≫ whiskerLeftIso B (e' i) ≪≫ ρ_ B)) hB'
  have h₂ (i : ι) : shiftOrthogonal (G' i) B := by
    refine shiftOrthogonal_of_tensorObj (e i) fun n f ↦ ?_
    rw [← cancel_epi ((shiftFunctor C n).mapIso (e' i)).inv, comp_zero]
    exact shiftOrthogonal_of_retract (.ofIso (β_ B (G i))) (h₁ (G i)) n _
  refine ObjectProperty.isZero_of_prop_of_rightOrthogonal _ (hG'.ge B trivial) ?_
  rw [ObjectProperty.rightOrthogonal_localizingClosure_iff]
  rintro _ ⟨i⟩ n f
  exact h₂ i n f

end CategoryTheory
