/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsFibreProductResidueIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable

/-!
# Points of a fibre product over a point with trivial residue field extension

Let `q : A ⟶ C` be a morphism of schemes of the big fppf site and let `a` be a point of `A` at
which `q` induces an isomorphism of residue fields `κ(q(a)) ≅ κ(a)`, as an elementary étale
neighbourhood does at its distinguished point.  For a presheaf `W` with a morphism to `h_C`, the
points of the fibre product `P = W ×_{h_C} h_A` lying over `a` are determined by their images in
`|W|`: two points of `|P|` with the same image in `|W|` and the same image `a` in `|A|` are equal.

This is the injectivity half of the description of the points of a fibre product above a pair
of points, in the special case where one residue field extension is trivial; it needs no
hypothesis on `W`.

## Implementation notes

A morphism `Spec K ⟶ A` with image `a` is a field embedding `κ(a) ⟶ K` followed by
`Spec κ(a) ⟶ A`, by Mathlib's `AlgebraicGeometry.Scheme.SpecToEquivOfField`; composing with `q`
precomposes the embedding with the residue field map of `q` at `a`, which is invertible.

For the points of the fibre product, two field-valued representatives with the same image in
`|W|` have a common field-valued extension there.  Restricting both representatives to it gives
two sections of `P` over the same field spectrum with the same component in `W`; their
components in `h_A` are morphisms from that field spectrum to `A` with image `a` agreeing over
`C`, hence equal by the first result, and so the two sections are equal, being sections of a
fibre product of presheaves.  That section is the common extension of the two representatives.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 02LE](https://stacks.math.columbia.edu/tag/02LE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The point of a represented presheaf cut out by a field-valued point is the image of the
closed point of the field spectrum under the morphism of schemes that point is. -/
theorem pointsToScheme_class_eq (A : BigFppfOver B S hS)
    (p : FieldValuedPoint B S hS (yoneda.obj A))
    (s : (BigFppfOver.toScheme B S hS).obj p.siteObject) :
    pointsToScheme B S hS A (p.class B S hS (yoneda.obj A)) =
      (BigFppfOver.toScheme B S hS).map p.value s := by
  rw [pointsToScheme_class]
  change (BigFppfOver.toScheme B S hS).map p.value (IsLocalRing.closedPoint p.carrier) = _
  congr 1
  exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier))))
    _ _

end Space

end AlgebraicGeometry

end
