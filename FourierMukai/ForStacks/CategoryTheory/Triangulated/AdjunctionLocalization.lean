/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.LocalizingSubcategory
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.DerivedQuotient
public import StacksFrontier.CategoryTheory.Triangulated.Quotient

/-!
# Verdier localizations from an adjunction

Let `L : C ⥤ D` be an exact functor of triangulated categories with right adjoint `R`.  If `L` and
`R` exchange triangulated subcategories `A₂` of `C` and `A₂'` of `D`, and the counit is an
isomorphism on `A₂'`, then `L : A₂ ⥤ A₂'` is the Verdier localization at the objects killed by `L`.
The same holds for smaller subcategories `A ⊆ A₂` and `A' ⊆ A₂'` if every object of `A'` is
isomorphic to the image of an object of `A`, and every morphism from an object of `A` to an object
of `A₂` killed by `L` factors through an object of `A` killed by `L`.

## Main results

* `CategoryTheory.Functor.isLocalization_lift_ι_comp_of_le`: the passage to smaller subcategories.
* `CategoryTheory.Adjunction.isLocalization_lift_ι_comp`: the first statement.
* `CategoryTheory.Adjunction.isLocalization_lift_ι_comp_of_le`: the second statement.

## References

* [Lan26c, Lemma A.4]
* J. Hall, D. Rydh, *Perfect complexes on algebraic stacks*, Compos. Math. 153 (2017), Lemma 3.4.
-/

public section

namespace CategoryTheory

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- For full subcategories `P ⊆ Q`, the objects of `P` as objects of `Q` form a category equivalent
to `P`. -/
private theorem isEquivalence_lift_inverseImage_ι {E : Type*} [Category* E]
    {P Q : ObjectProperty E} (h : P ≤ Q) :
    (P.lift ((P.inverseImage Q.ι).ι ⋙ Q.ι) fun X ↦ X.property).IsEquivalence where
  faithful := Functor.Faithful.of_comp_iso (P.liftCompιIso ((P.inverseImage Q.ι).ι ⋙ Q.ι) _)
  full := Functor.Full.of_comp_faithful_iso (P.liftCompιIso ((P.inverseImage Q.ι).ι ⋙ Q.ι) _)
  essSurj := ⟨fun X ↦ ⟨⟨⟨X.obj, h _ X.property⟩, X.property⟩, ⟨Iso.refl _⟩⟩⟩

private theorem isVerdierLeftLocalizing_inverseImage_ι {E : Type*} [Category* E]
    {P Q B : ObjectProperty E} (h : P ≤ Q)
    (hfac : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), P X → Q Y → B Y →
      ∃ (Z : E) (a : X ⟶ Z) (b : Z ⟶ Y), P Z ∧ B Z ∧ a ≫ b = f) :
    (P.inverseImage Q.ι).IsVerdierLeftLocalizing (B.inverseImage Q.ι) :=
  ⟨fun {X Y} f hX hY ↦ by
    obtain ⟨Z, a, b, hZ, hZ', hab⟩ := hfac f.hom hX Y.property hY
    exact ⟨⟨Z, h _ hZ⟩, Q.homMk a, Q.homMk b, hZ, hZ', ObjectProperty.hom_ext _ hab⟩⟩

/-- **Verdier localization of smaller subcategories.**  Let the exact functor `L : C ⥤ D` restrict
to the Verdier localization `A₂ ⥤ A₂'` at the objects of `A₂` killed by `L`, and let `A ⊆ A₂` and
`A' ⊆ A₂'` with `L(A) ⊆ A'`.  If every object of `A'` is isomorphic to `L X` for some `X` in `A`,
and every morphism from an object of `A` to an object of `A₂` killed by `L` factors through an
object of `A` killed by `L`, then `L : A ⥤ A'` is the Verdier localization at the objects of `A`
killed by `L`. -/
theorem Functor.isLocalization_lift_ι_comp_of_le [CategoryTheory.IsTriangulated C] (L : C ⥤ D)
    [L.CommShift ℤ] [L.IsTriangulated] {A A₂ : ObjectProperty C} {A' A₂' : ObjectProperty D}
    [A₂.IsTriangulated] [A.IsTriangulated] [A.IsClosedUnderIsomorphisms] (hA : A ≤ A₂)
    (hA' : A' ≤ A₂') (hL : ∀ X : A₂.FullSubcategory, A₂' ((A₂.ι ⋙ L).obj X))
    (hloc : (A₂'.lift (A₂.ι ⋙ L) hL).IsLocalization (L.kernel.inverseImage A₂.ι).trW)
    (h : ∀ X : A.FullSubcategory, A' ((A.ι ⋙ L).obj X))
    (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), A X → A₂ Y → L.kernel Y →
      ∃ (Z : C) (a : X ⟶ Z) (b : Z ⟶ Y), A Z ∧ L.kernel Z ∧ a ≫ b = f)
    (hess : ∀ Y, A' Y → ∃ X, A X ∧ Nonempty (L.obj X ≅ Y)) :
    (A'.lift (A.ι ⋙ L) h).IsLocalization (L.kernel.inverseImage A.ι).trW := by
  let L₂ := A₂'.lift (A₂.ι ⋙ L) hL
  let A₃ := A.inverseImage A₂.ι
  let B₃ := L.kernel.inverseImage A₂.ι
  let A₃' := A'.inverseImage A₂'.ι
  have := (Functor.isTriangulated_and_isSaturated_kernel L).1
  have : L₂.IsLocalization B₃.trW := hloc
  have : A₃.IsVerdierLeftLocalizing B₃ := isVerdierLeftLocalizing_inverseImage_ι hA hfac
  have h₃ (X : A₃.FullSubcategory) : A₃' ((A₃.ι ⋙ L₂).obj X) := h ⟨X.obj.obj, X.property⟩
  have : (A₃'.lift (A₃.ι ⋙ L₂) h₃).IsLocalization (B₃.inverseImage A₃.ι).trW :=
    ObjectProperty.isLocalization_lift_ι_comp A₃ B₃ L₂ h₃ fun Y hY ↦ by
      obtain ⟨X, hX, ⟨e⟩⟩ := hess Y.obj hY
      exact ⟨⟨X, hA _ hX⟩, hX, ⟨A₂'.isoMk e⟩⟩
  -- the objects of `A` as objects of `A₂`, and those of `A'` as objects of `A₂'`
  let E : A₃.FullSubcategory ⥤ A.FullSubcategory := A.lift (A₃.ι ⋙ A₂.ι) fun X ↦ X.property
  let E' : A₃'.FullSubcategory ⥤ A'.FullSubcategory := A'.lift (A₃'.ι ⋙ A₂'.ι) fun X ↦ X.property
  have : E.IsEquivalence := isEquivalence_lift_inverseImage_ι hA
  have : E'.IsEquivalence := isEquivalence_lift_inverseImage_ι hA'
  have hiso {X Y : A₃.FullSubcategory} (f : X ⟶ Y) (hf : (B₃.inverseImage A₃.ι).trW f) :
      IsIso (L.map f.hom.hom) := by
    have := Localization.inverts (A₃'.lift (A₃.ι ⋙ L₂) h₃) _ f hf
    exact inferInstanceAs (IsIso ((A₃'.ι ⋙ A₂'.ι).map ((A₃'.lift (A₃.ι ⋙ L₂) h₃).map f)))
  have : CatCommSq E.asEquivalence.functor (A₃'.lift (A₃.ι ⋙ L₂) h₃) (A'.lift (A.ι ⋙ L) h)
      E'.asEquivalence.functor := ⟨Iso.refl _⟩
  refine Functor.IsLocalization.of_equivalences (A₃'.lift (A₃.ι ⋙ L₂) h₃) (B₃.inverseImage A₃.ι).trW
    (A'.lift (A.ι ⋙ L) h) _ E.asEquivalence E'.asEquivalence
    (fun X Y f hf ↦ MorphismProperty.le_isoClosure _ _
      (((A.ι ⋙ L).trW_kernel_iff_isIso_map (E.map f)).2 (hiso f hf))) fun X Y f hf ↦ ?_
  have := ((A.ι ⋙ L).trW_kernel_iff_isIso_map f).1 hf
  have : IsIso (A'.ι.map ((A'.lift (A.ι ⋙ L) h).map f)) := this
  exact isIso_of_reflects_iso _ A'.ι

namespace Adjunction

variable {L : C ⥤ D} [L.CommShift ℤ] [L.IsTriangulated] {R : D ⥤ C} (adj : L ⊣ R)
  {A A₂ : ObjectProperty C} {A' A₂' : ObjectProperty D} [A₂.IsTriangulated]

include adj in
/-- **An exact functor with a right adjoint and invertible counit is a Verdier localization**, on
subcategories exchanged by the two functors. -/
theorem isLocalization_lift_ι_comp (hL : ∀ X : A₂.FullSubcategory, A₂' ((A₂.ι ⋙ L).obj X))
    (hR : ∀ Y : A₂'.FullSubcategory, A₂ ((A₂'.ι ⋙ R).obj Y))
    (hε : ∀ Y, A₂' Y → IsIso (adj.counit.app Y)) :
    (A₂'.lift (A₂.ι ⋙ L) hL).IsLocalization (L.kernel.inverseImage A₂.ι).trW := by
  let L₂ := A₂'.lift (A₂.ι ⋙ L) hL
  let R₂ := A₂.lift (A₂'.ι ⋙ R) hR
  let adj₂ : L₂ ⊣ R₂ := adj.restrictFullyFaithful A₂.fullyFaithfulι A₂'.fullyFaithfulι
    (Iso.refl _) (Iso.refl _)
  have hε₂ : IsIso adj₂.counit := by
    have (Y : A₂'.FullSubcategory) : IsIso (adj₂.counit.app Y) := by
      have h : A₂'.ι.map (adj₂.counit.app Y) = adj.counit.app Y.obj := by
        rw [adj.map_restrictFullyFaithful_counit_app]
        exact (Category.id_comp _).trans
          ((congrArg (· ≫ _) (L.map_id _)).trans (Category.id_comp _))
      have := hε Y.obj Y.property
      have : IsIso (A₂'.ι.map (adj₂.counit.app Y)) := h ▸ this
      exact isIso_of_reflects_iso _ A₂'.ι
    exact NatIso.isIso_of_isIso_app _
  have hf := adj₂.fullyFaithfulROfIsIsoCounit
  have := hf.full
  have := hf.faithful
  have h := adj₂.isLocalization
  convert h using 1
  ext X Y f
  refine ((A₂.ι ⋙ L).trW_kernel_iff_isIso_map f).trans ?_
  exact ⟨fun h ↦ (isIso_iff_of_reflects_iso (L₂.map f) A₂'.ι).1 h,
    fun h ↦ (isIso_iff_of_reflects_iso (L₂.map f) A₂'.ι).2 h⟩

include adj in
/-- **Verdier localization of smaller subcategories.**  In the situation of
`isLocalization_lift_ι_comp`, let `A ⊆ A₂` and `A' ⊆ A₂'` with `L(A) ⊆ A'`.  If every object of `A'`
is isomorphic to `L X` for some `X` in `A`, and every morphism from an object of `A` to an object of
`A₂` killed by `L` factors through an object of `A` killed by `L`, then `L : A ⥤ A'` is the Verdier
localization at the objects of `A` killed by `L`. -/
theorem isLocalization_lift_ι_comp_of_le [CategoryTheory.IsTriangulated C] [A.IsTriangulated]
    [A.IsClosedUnderIsomorphisms] (hA : A ≤ A₂) (hA' : A' ≤ A₂')
    (hL : ∀ X : A₂.FullSubcategory, A₂' ((A₂.ι ⋙ L).obj X))
    (hR : ∀ Y : A₂'.FullSubcategory, A₂ ((A₂'.ι ⋙ R).obj Y))
    (hε : ∀ Y, A₂' Y → IsIso (adj.counit.app Y))
    (h : ∀ X : A.FullSubcategory, A' ((A.ι ⋙ L).obj X))
    (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), A X → A₂ Y → L.kernel Y →
      ∃ (Z : C) (a : X ⟶ Z) (b : Z ⟶ Y), A Z ∧ L.kernel Z ∧ a ≫ b = f)
    (hess : ∀ Y, A' Y → ∃ X, A X ∧ Nonempty (L.obj X ≅ Y)) :
    (A'.lift (A.ι ⋙ L) h).IsLocalization (L.kernel.inverseImage A.ι).trW :=
  L.isLocalization_lift_ι_comp_of_le hA hA' hL (adj.isLocalization_lift_ι_comp hL hR hε) h hfac hess

end Adjunction

end CategoryTheory
