/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.Coproduct
import FourierMukai.WeakApproximability.HomVanishing

/-!
# Coproduct and extension closures in a coreflective triangulated subcategory

Let `P` be a triangulated subcategory, closed under isomorphisms, of a pretriangulated category `C`
whose inclusion has a right adjoint.  Coproducts and extensions of objects of `P` formed in `C`
stay in `P`, so an object of `P` that lies in the closure `Coprod`, formed in `C`, of a class of
objects of `P` lies in the closure formed in `P`.

## Main results

* `FourierMukai.WeakApproximability.coprod_le_of_coreflective`: the closure in `C` of a class of
  objects of `P` is contained in `P`.
* `FourierMukai.WeakApproximability.coprod_inverseImage_ι`: an object of `P` that lies in the
  closure in `C` of a class `Q` of objects of `P` lies in the closure in `P` of `Q`.
* `FourierMukai.WeakApproximability.inverseImage_ι_shiftInterval`: the shifts of an object of `P`
  are the same in `P` and in `C`.
* `FourierMukai.WeakApproximability.homZeroLeft_shift_obj`: vanishing of maps from the shifts of an
  object of `P` passes from `P` to `C`.
-/

namespace FourierMukai.WeakApproximability

open CategoryTheory Limits Pretriangulated Triangulated

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [Coreflective P.ι]

/-- The closure under coproducts and extensions, formed in `C`, of a class of objects of a
coreflective triangulated subcategory `P` is contained in `P`. -/
theorem coprod_le_of_coreflective {Q : ObjectProperty C} (hQ : Q ≤ P) : Coprod.{v} Q ≤ P := by
  have (J : Type v) : P.IsClosedUnderColimitsOfShape (Discrete J) :=
    FourierMukai.CategoricalPreliminaries.isClosedUnderColimitsOfShape_coreflective P (Discrete J)
  exact Coprod.le hQ

/-- An object of a coreflective triangulated subcategory `P` of `C` that lies in the closure, formed
in `C`, of a class `Q` of objects of `P` lies in the closure of `Q` formed in `P`. -/
theorem coprod_inverseImage_ι {Q : ObjectProperty C} (hQ : Q ≤ P) {X : P.FullSubcategory}
    (hX : Coprod.{v} Q X.obj) : Coprod.{v} (Q.inverseImage P.ι) X := by
  have hP := coprod_le_of_coreflective P hQ
  suffices ∀ {Y : C} (hY : Coprod.{v} Q Y),
      Coprod.{v} (Q.inverseImage P.ι) (⟨Y, hP Y hY⟩ : P.FullSubcategory) from this hX
  intro Y hY
  induction hY with
  | of_mem Y hY => exact .of_mem _ hY
  | of_isoClosure e hY ih => exact .of_isoClosure (P.isoMk e) ih
  | @of_colimitPresentation Y J pres hmem ih =>
    let D : Discrete J ⥤ P.FullSubcategory := P.lift pres.diag fun j ↦ hP _ (hmem j)
    exact .of_colimitPresentation (J := J)
      { diag := D
        ι := { app := fun j ↦ P.homMk (pres.ι.app j) }
        isColimit := isColimitOfReflects P.ι pres.isColimit } ih
  | of_extension T hT h₁ h₃ ih₁ ih₃ =>
    let X₁ : P.FullSubcategory := ⟨T.obj₁, hP _ h₁⟩
    let T' : Triangle P.FullSubcategory := Triangle.mk
      (P.homMk T.mor₁ : X₁ ⟶ ⟨T.obj₂, hP _ (.of_extension T hT h₁ h₃)⟩)
      (P.homMk T.mor₂ : _ ⟶ ⟨T.obj₃, hP _ h₃⟩)
      (P.fullyFaithfulι.preimage (T.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X₁))
    refine .of_extension T' ?_ ih₁ ih₃
    rw [← P.ι.map_distinguished_iff]
    have h : (P.ι.mapTriangle.obj T').mor₃ = T.mor₃ := by
      change P.ι.map (P.fullyFaithfulι.preimage _) ≫ (P.ι.commShiftIso (1 : ℤ)).hom.app X₁ = _
      rw [P.fullyFaithfulι.map_preimage, Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _
    refine isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (.refl _) (.refl _) (.refl _) ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

omit [P.IsClosedUnderIsomorphisms] [Coreflective P.ι] in
/-- The shifts by an interval of an object of a triangulated subcategory `P` are the same in `P`
and in the ambient category. -/
theorem inverseImage_ι_shiftInterval (G : P.FullSubcategory) (a b : ℤ) :
    (shiftInterval G.obj a b).inverseImage P.ι = shiftInterval G a b := by
  ext X
  constructor
  · rintro ⟨k, hk₀, hk₁, ⟨e⟩⟩
    exact ⟨k, hk₀, hk₁, ⟨P.fullyFaithfulι.preimageIso
      (e ≪≫ ((P.ι.commShiftIso (-k)).app G).symm)⟩⟩
  · rintro ⟨k, hk₀, hk₁, ⟨e⟩⟩
    exact ⟨k, hk₀, hk₁, ⟨P.ι.mapIso e ≪≫ (P.ι.commShiftIso (-k)).app G⟩⟩

omit [P.IsClosedUnderIsomorphisms] [Coreflective P.ι] in
/-- A triangulated subcategory `P` is full and closed under shifts, so an object of `P` with no
nonzero map from a shift of `G` in `P` has none in the ambient category. -/
theorem homZeroLeft_shift_obj {G F : P.FullSubcategory} {n : ℤ} (h : homZeroLeft F (G⟦n⟧)) :
    homZeroLeft F.obj (G.obj⟦n⟧) := by
  refine (homZeroLeft F.obj).prop_of_iso ((P.ι.commShiftIso n).app G) fun g ↦ ?_
  exact (P.ι.map_preimage g).symm.trans ((congrArg P.ι.map (h _)).trans (P.ι.map_zero _ _))

end FourierMukai.WeakApproximability
