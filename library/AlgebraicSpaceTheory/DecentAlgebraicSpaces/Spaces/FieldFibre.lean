/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# The fibre of a morphism of algebraic spaces over a field-valued point

Let `f : X ⟶ Y` be a morphism of presheaves on the big fppf site of `S` and `p` a field-valued point
of `Y`, a section of `Y` over the spectrum of a field `k`. The *set-theoretic fibre* is the subset
`f^{-1}({y}) ⊂ |X|` over the point `y` that `p` represents; the *field fibre* is
`X_k = X ×_Y Spec(k)`. The map `|X_k| → |X|` has the set-theoretic fibre as its image.

## Main definitions

* `AlgebraicGeometry.Space.setFibre`: the set-theoretic fibre
* `AlgebraicGeometry.Space.fieldFibre`: the field fibre
* `AlgebraicGeometry.Space.FieldValuedPoint.tautological`: the point of `Spec(k)` given by the
  identity

## Main results

* `AlgebraicGeometry.Space.subsingleton_points_yoneda_siteObject`: `|Spec(k)|` has at most one point
* `AlgebraicGeometry.Space.range_pointsMap_fst_fieldFibre`: the image of `|X_k| → |X|` is the
  set-theoretic fibre
* `AlgebraicGeometry.Space.finite_setFibre_of_finite_fieldFibre`: if `|X_k|` is finite, so is
  `f^{-1}({y})`

## References

* [Stacks Project, Tag 0ACK](https://stacks.math.columbia.edu/tag/0ACK)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The two fibres -/

/-- The set-theoretic fibre `f^{-1}({y}) ⊂ |X|` of `f : X ⟶ Y` over the point `y` of `|Y|`
represented by a field-valued point `p`. -/
abbrev setFibre (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y) :
    Set (points B S hS X) :=
  {x | pointsMap B S hS X f x = p.class B S hS Y}

/-- The field fibre `X_k = X ×_Y Spec(k)` of `f : X ⟶ Y` over a field-valued point `p` of
`Y` with field of definition `k`. -/
noncomputable abbrev fieldFibre (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y) :
    (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  pullback f (yonedaEquiv.symm p.value)

/-! ### The point set of the spectrum of a field -/

/-- The tautological field-valued point of `Spec(k)`, viewed as a representable presheaf, where `k`
is the field of a field-valued point `p`: its section is the identity. -/
noncomputable def FieldValuedPoint.tautological (p : FieldValuedPoint B S hS Y) :
    FieldValuedPoint B S hS (yoneda.obj p.siteObject) where
  carrier := p.carrier
  contained := p.contained
  toBase := p.toBase
  value := 𝟙 _

/-- Every field-valued point of `Spec(k)`, viewed as a representable presheaf, dominates the
tautological one. -/
theorem FieldValuedPoint.dominates_tautological (p : FieldValuedPoint B S hS Y)
    (r : FieldValuedPoint B S hS (yoneda.obj p.siteObject)) :
    Dominates B S hS (yoneda.obj p.siteObject) r (tautological B S hS p) :=
  ⟨r.value, Category.comp_id r.value⟩

/-- Every field-valued point of `Spec(k)`, viewed as a representable presheaf, represents the
same point as the tautological one. -/
theorem FieldValuedPoint.class_eq_class_tautological (p : FieldValuedPoint B S hS Y)
    (r : FieldValuedPoint B S hS (yoneda.obj p.siteObject)) :
    r.class B S hS _ = (tautological B S hS p).class B S hS _ :=
  class_eq_class_of_hasCommonExtension B S hS _
    ⟨r, dominates_refl B S hS _ r, dominates_tautological B S hS p r⟩

/-- The point set of the spectrum of a field, viewed as a representable presheaf on the site, has at
most one point. -/
theorem subsingleton_points_yoneda_siteObject (p : FieldValuedPoint B S hS Y) :
    Subsingleton (points B S hS (yoneda.obj p.siteObject)) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quot.ind with | _ a =>
  induction b using Quot.ind with | _ b =>
  exact (FieldValuedPoint.class_eq_class_tautological B S hS p a).trans
    (FieldValuedPoint.class_eq_class_tautological B S hS p b).symm

/-- The morphism `Spec(k) ⟶ Y` given by `p` carries the tautological point of `Spec(k)` to `p`. -/
theorem FieldValuedPoint.map_tautological (p : FieldValuedPoint B S hS Y) :
    map B S hS (yoneda.obj p.siteObject) (yonedaEquiv.symm p.value)
      (tautological B S hS p) = p := by
  have hv := yonedaEquiv.apply_symm_apply p.value
  rw [yonedaEquiv_apply] at hv
  cases p with | _ K hK tb v => exact congrArg _ hv

/-- The morphism `Spec(k) ⟶ Y` given by `p` sends the tautological point of `|Spec(k)|` to the point
represented by `p`. -/
theorem FieldValuedPoint.pointsMap_class_tautological (p : FieldValuedPoint B S hS Y) :
    pointsMap B S hS (yoneda.obj p.siteObject) (yonedaEquiv.symm p.value)
      ((tautological B S hS p).class B S hS _) = p.class B S hS Y := by
  rw [pointsMap_class, map_tautological]

/-- The morphism `Spec(k) ⟶ Y` given by `p` sends every point of `|Spec(k)|` to the point
represented by `p`. -/
theorem FieldValuedPoint.pointsMap_eq_class (p : FieldValuedPoint B S hS Y)
    (z : points B S hS (yoneda.obj p.siteObject)) :
    pointsMap B S hS (yoneda.obj p.siteObject) (yonedaEquiv.symm p.value) z =
      p.class B S hS Y := by
  rw [(subsingleton_points_yoneda_siteObject B S hS p).elim z
    ((tautological B S hS p).class B S hS _)]
  exact pointsMap_class_tautological B S hS p

/-- The morphism `Spec(k) ⟶ Y` given by `p` sends the class of every field-valued point of `Spec(k)`
to the point represented by `p`. -/
theorem FieldValuedPoint.pointsMap_class_eq_class (p : FieldValuedPoint B S hS Y)
    (q : FieldValuedPoint B S hS (yoneda.obj p.siteObject)) :
    pointsMap B S hS (yoneda.obj p.siteObject) (yonedaEquiv.symm p.value)
        (q.class B S hS (yoneda.obj p.siteObject)) = p.class B S hS Y :=
  pointsMap_eq_class B S hS p _

/-! ### The comparison map from the field fibre -/

/-- Let `W` be the base change of `f : X ⟶ Y` along the morphism `Spec(k) ⟶ Y` given by a
field-valued point `p`. The image of `|W| → |X|` is the set-theoretic fibre of `f` over the point
represented by `p`. -/
theorem range_pointsMap_of_isPullback {f : X ⟶ Y} {p : FieldValuedPoint B S hS Y}
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i : W ⟶ X} {g : W ⟶ yoneda.obj p.siteObject}
    (sq : IsPullback i g f (yonedaEquiv.symm p.value)) :
    Set.range (pointsMap B S hS W i) = setFibre B S hS f p := by
  have hp := FieldValuedPoint.pointsMap_eq_class B S hS p
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    exact (pointsMap_apply_comm B S hS sq.w w).trans (hp _)
  · obtain ⟨w, hw, -⟩ := exists_points_of_isPullback B S hS sq x
      ((FieldValuedPoint.tautological B S hS p).class B S hS _) (hx.trans (hp _).symm)
    exact ⟨w, hw⟩

/-- The image of `|X_k| → |X|`, for the field fibre `X_k` of `f : X ⟶ Y` over a field-valued point
`p`, is the set-theoretic fibre over the point represented by `p`. -/
theorem range_pointsMap_fst_fieldFibre (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y) :
    Set.range (pointsMap B S hS (fieldFibre B S hS f p)
        (pullback.fst f (yonedaEquiv.symm p.value))) =
      setFibre B S hS f p :=
  range_pointsMap_of_isPullback B S hS (IsPullback.of_hasPullback f (yonedaEquiv.symm p.value))

/-- If the point set of the field fibre `X_k` of a morphism `f : X ⟶ Y` of algebraic spaces is
finite, then the set-theoretic fibre `f^{-1}({y}) ⊂ |X|` is finite. -/
@[stacks 0ACK "condition (4) implies condition (1)"]
theorem finite_setFibre_of_finite_fieldFibre
    (_hX : IsAlgebraicSpace B S hS X) (_hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y)
    (hfinite : (Set.univ : Set (points B S hS (fieldFibre B S hS f p))).Finite) :
    (setFibre B S hS f p).Finite := by
  rw [← range_pointsMap_fst_fieldFibre B S hS f p, ← Set.image_univ]
  exact hfinite.image _

end AlgebraicGeometry.Space

end
