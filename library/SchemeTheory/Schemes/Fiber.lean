/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Fibres over field-valued points

The base change of a morphism `Y ⟶ X` along a morphism `Spec L ⟶ X`, `L` a field, is the base
change to `L` of the fibre over the image of `Spec L`.

## Main results

* `AlgebraicGeometry.exists_isPullback_specMap_of_fromSpecResidueField`: the base change along
  `Spec L ⟶ X` as a base change of the fibre along a homomorphism of fields `κ(s) ⟶ L`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `C` be the fibre of `f : Y ⟶ X` over a point `s`, and let `Spec L ⟶ X` be a point with
image `s`, `L` a field.  The base change of `Y` along `Spec L ⟶ X` is the base change of `C`
along a homomorphism `κ(s) ⟶ L`. -/
theorem exists_isPullback_specMap_of_fromSpecResidueField {X Y C W : Scheme.{u}} {f : Y ⟶ X}
    {s : X} {q : C ⟶ Y} {c : C ⟶ Spec (X.residueField s)}
    (sq : IsPullback q c f (X.fromSpecResidueField s)) {L : Type u} [Field L]
    {ξ : Spec (.of L) ⟶ X} (hξ : ξ (IsLocalRing.closedPoint L) = s) {a : W ⟶ Y}
    {π : W ⟶ Spec (.of L)} (sqW : IsPullback a π f ξ) :
    ∃ (φ : X.residueField s ⟶ .of L) (b : W ⟶ C), IsPullback b π c (Spec.map φ) := by
  subst hξ
  let φ := X.descResidueField (Scheme.stalkClosedPointTo ξ)
  have hφ : Spec.map φ ≫ X.fromSpecResidueField _ = ξ :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L X ξ
  have hw : a ≫ f = (π ≫ Spec.map φ) ≫ X.fromSpecResidueField _ := by
    rw [Category.assoc, hφ, sqW.w]
  exact ⟨φ, sq.lift a _ hw,
    .of_right (by rwa [sq.lift_fst, hφ]) (sq.lift_snd _ _ _) sq⟩

end AlgebraicGeometry
