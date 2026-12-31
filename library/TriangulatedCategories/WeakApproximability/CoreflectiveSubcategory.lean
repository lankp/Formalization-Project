/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Generation.Coproduct
public import TriangulatedCategories.Pretriangulated
public import TriangulatedCategories.WeakApproximability.HomVanishing

/-!
# Coproduct and extension closures in a coreflective triangulated subcategory

Let `P` be a triangulated subcategory, closed under isomorphisms, of a pretriangulated category `C`
whose inclusion has a right adjoint.  Coproducts and extensions of objects of `P` formed in `C`
stay in `P`, so an object of `P` that lies in the closure `Coprod`, formed in `C`, of a class of
objects of `P` lies in the closure formed in `P`.

## Main results

* `DCAG.WeakApproximability.coprod_le_of_coreflective`: the closure in `C` of a class of
  objects of `P` is contained in `P`.
* `DCAG.WeakApproximability.coprod_inverseImage_ι`: an object of `P` that lies in the
  closure in `C` of a class `Q` of objects of `P` lies in the closure in `P` of `Q`.
* `DCAG.WeakApproximability.inverseImage_ι_shiftInterval`: the shifts of an object of `P`
  are the same in `P` and in `C`.
* `DCAG.WeakApproximability.homZeroLeft_shift_obj`: vanishing of maps from the shifts of an
  object of `P` passes from `P` to `C`.
-/

public section

namespace DCAG.WeakApproximability

open CategoryTheory Limits Pretriangulated Triangulated

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [Coreflective P.ι]

/-- The closure under coproducts and extensions, formed in `C`, of a class of objects of a
coreflective triangulated subcategory `P` is contained in `P`. -/
theorem coprod_le_of_coreflective {Q : ObjectProperty C} (hQ : Q ≤ P) : Coprod.{v} Q ≤ P := by
  have (J : Type v) : P.IsClosedUnderColimitsOfShape (Discrete J) :=
    DCAG.CategoricalPreliminaries.isClosedUnderColimitsOfShape_coreflective P (Discrete J)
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
    obtain ⟨δ, hδ⟩ := P.exists_distTriang_homMk hT (hP _ h₁)
      (hP _ (.of_extension T hT h₁ h₃)) (hP _ h₃)
    exact .of_extension _ hδ ih₁ ih₃

omit [P.IsClosedUnderIsomorphisms] [Coreflective P.ι] in
/-- The shifts by an interval of an object of a triangulated subcategory `P` are the same in `P`
and in the ambient category. -/
theorem inverseImage_ι_shiftInterval (G : P.FullSubcategory) (a b : ℤ) :
    (shiftInterval G.obj a b).inverseImage P.ι = shiftInterval G a b := by
  ext X
  rw [ObjectProperty.prop_inverseImage_iff, shiftInterval_iff, shiftInterval_iff]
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
  refine (homZeroLeft F.obj).prop_of_iso ((P.ι.commShiftIso n).app G)
    (homZeroLeft_iff.mpr fun g ↦ ?_)
  exact (P.ι.map_preimage g).symm.trans
    ((congrArg P.ι.map (homZeroLeft_iff.mp h _)).trans (P.ι.map_zero _ _))

end DCAG.WeakApproximability
