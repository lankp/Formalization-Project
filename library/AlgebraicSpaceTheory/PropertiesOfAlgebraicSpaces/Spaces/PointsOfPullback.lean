/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsOfPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points

/-!
# Points of a cartesian square of presheaves

For a cartesian square of presheaves on the big fppf site of `S` with corners `W`, `X`, `Z`, `Y`,
the map $|W| \to |X| \times_{|Y|} |Z|$ is surjective.  It is not injective in general, already for
spectra of fields.

## Main results

* `AlgebraicGeometry.Space.exists_points_of_isPullback`: two points of `X` and `Z` with the same
  image in `Y` come from a point of `W`.

## References

* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If a morphism `α` of the site carries the value of `x` to the image under `p` of the value of
`r`, then `p` maps the class of `r` to that of `x`. -/
private theorem pointsMap_class_eq_of_map {F X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ X)
    (x : FieldValuedPoint B S hS X) (r : FieldValuedPoint B S hS F)
    (α : r.siteObject ⟶ x.siteObject)
    (h : X.map α.op x.value = p.app _ r.value) :
    pointsMap B S hS F p (FieldValuedPoint.class B S hS F r) =
      FieldValuedPoint.class B S hS X x := by
  rw [pointsMap_class]
  exact FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS X
    ⟨_, FieldValuedPoint.dominates_refl B S hS X _, ⟨α, h⟩⟩

/-- In a cartesian square of presheaves on the big fppf site of `S`, a point of `X` and a point of
`Z` with the same image in `Y` are the images of a point of `W`. -/
theorem exists_points_of_isPullback {W X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (sq : IsPullback p q f g) (a : points B S hS X) (b : points B S hS Z)
    (hab : pointsMap B S hS X f a = pointsMap B S hS Z g b) :
    ∃ w : points B S hS W,
      pointsMap B S hS W p w = a ∧ pointsMap B S hS W q w = b := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  obtain ⟨z, rfl⟩ := Quot.exists_rep b
  rw [pointsMap_class, pointsMap_class, FieldValuedPoint.class_eq_class_iff] at hab
  obtain ⟨r, α, β, hcomm⟩ : ∃ (r : FieldValuedPoint B S hS Y)
      (α : r.siteObject ⟶ x.siteObject) (β : r.siteObject ⟶ z.siteObject),
      Y.map α.op (f.app (Opposite.op x.siteObject) x.value) =
        Y.map β.op (g.app (Opposite.op z.siteObject) z.value) := by
    obtain ⟨r, ⟨α, hα⟩, ⟨β, hβ⟩⟩ := hab
    exact ⟨r, α, β, hα.trans hβ.symm⟩
  have hsq : yonedaEquiv.symm (X.map α.op x.value) ≫ f =
      yonedaEquiv.symm (Z.map β.op z.value) ≫ g := by
    refine yonedaEquiv.injective ?_
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      NatTrans.naturality_apply, NatTrans.naturality_apply]
  refine ⟨FieldValuedPoint.class B S hS W
    { carrier := r.carrier, contained := r.contained, toBase := r.toBase
      value := yonedaEquiv (sq.lift _ _ hsq) }, ?_, ?_⟩
  · refine pointsMap_class_eq_of_map B S hS p _ _ α ?_
    rw [← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  · refine pointsMap_class_eq_of_map B S hS q _ _ β ?_
    rw [← yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]

end AlgebraicGeometry.Space

end
