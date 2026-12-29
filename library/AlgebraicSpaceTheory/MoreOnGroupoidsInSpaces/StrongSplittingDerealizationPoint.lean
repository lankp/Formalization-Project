/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/StrongSplittingDerealizationPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.StrongSplittingEtaleScheme

/-!
# De-realizing a residue field point, a separated morphism and a restriction

Let `G` be a groupoid scheme over `S` whose object scheme a big fppf site contains, let `u` be a
point of its object scheme, and let `U'` be an algebraic space over `S` with a morphism to the
object space of the realization of `G` and with representable underlying presheaf, so that `U'`
is the space represented by a scheme `Y` over `S` with a morphism `q : Y ⟶ U`.  A section of
`U'` over `Spec κ(u)` lying over the canonical morphism `Spec κ(u) ⟶ U` is then a point `y` of
`Y` above `u` with `κ(u) = κ(y)`; `q` is separated as soon as the morphism of spaces is; and the
restriction of the realization along the morphism represented by `q` has the same arrow space as
the restriction along the morphism out of `U'`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_base_closedPoint`: a section of a morphism
  of schemes over the spectrum of the residue field at a point `y` carries the closed point to a
  point above `y` whose residue field is `κ(y)`; its existential form is
  `AlgebraicGeometry.Scheme.Hom.exists_isIso_residueFieldMap_of_specResidueField`.

## References

* [Stacks Project, Tag 04RX](https://stacks.math.columbia.edu/tag/04RX)
* [Stacks Project, Tag 04RZ](https://stacks.math.columbia.edu/tag/04RZ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **The point determined by a morphism from the spectrum of a residue field.**  A morphism
`Spec κ(y) ⟶ X` over the canonical morphism `Spec κ(y) ⟶ Y` carries the closed point to a point
of `X` above `y` with `κ(y) = κ(x)`.

Such a morphism is a point `x` of `X` together with an embedding `κ(x) ⟶ κ(y)`, by
`AlgebraicGeometry.Scheme.SpecToEquivOfField`, and that point is the image of the closed point;
lying over the canonical morphism makes the embedding a retraction of the residue field map of
`f` at `x`, which forces it to be an isomorphism. -/
theorem isIso_residueFieldMap_base_closedPoint {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (w : Spec (Y.residueField y) ⟶ X) (hw : w ≫ f = Y.fromSpecResidueField y) :
    f.base (w.base (IsLocalRing.closedPoint (Y.residueField y))) = y ∧
      IsIso (f.residueFieldMap (w.base (IsLocalRing.closedPoint (Y.residueField y)))) := by
  have hspec : Scheme.SpecToEquivOfField (Y.residueField y) Y (Y.fromSpecResidueField y) =
      ⟨y, CommRingCat.ofHom (RingHom.id (Y.residueField y))⟩ := by
    apply (Scheme.SpecToEquivOfField (Y.residueField y) Y).symm.injective
    rw [(Scheme.SpecToEquivOfField (Y.residueField y) Y).symm_apply_apply]
    change Y.fromSpecResidueField y =
      Spec.map (𝟙 (.of (Y.residueField y))) ≫ Y.fromSpecResidueField y
    rw [Spec.map_id, Category.id_comp]
  have hcomp := congrArg (Scheme.SpecToEquivOfField (Y.residueField y) Y) hw
  rw [hspec] at hcomp
  obtain ⟨e₀, hσ⟩ := Scheme.SpecToEquivOfField_eq_iff.1 hcomp
  have hdec := Scheme.descResidueField_stalkClosedPointTo_comp f w
  refine ⟨e₀, isIso_residueFieldMap_of_retraction f _
      ((Scheme.SpecToEquivOfField (Y.residueField y) X w).2 ≫
        (Y.residueFieldCongr e₀).inv) ?_⟩
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun k => k ≫ (Y.residueFieldCongr e₀).inv)
    (hdec.symm.trans hσ)).trans ?_
  exact (congrArg (fun k => k ≫ (Y.residueFieldCongr e₀).inv)
    (Category.comp_id (Y.residueFieldCongr e₀).hom)).trans
    (Y.residueFieldCongr e₀).hom_inv_id

/-- A morphism of schemes which admits a section over the spectrum of the residue field at a
point `y` has a point above `y` whose residue field is `κ(y)`. -/
theorem exists_isIso_residueFieldMap_of_specResidueField {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (w : Spec (Y.residueField y) ⟶ X) (hw : w ≫ f = Y.fromSpecResidueField y) :
    ∃ x : X, f.base x = y ∧ IsIso (f.residueFieldMap x) :=
  ⟨_, (isIso_residueFieldMap_base_closedPoint f y w hw).1,
    (isIso_residueFieldMap_base_closedPoint f y w hw).2⟩

end AlgebraicGeometry.Scheme.Hom

end

end
