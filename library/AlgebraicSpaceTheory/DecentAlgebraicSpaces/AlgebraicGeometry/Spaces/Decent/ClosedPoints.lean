/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ClosedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EffectiveEtaleDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField

/-!
# Closed points above a closed point of the base

Let `X` be an algebraic space over a scheme `S` and let `Spec k ⟶ X ⟶ S` be a commutative
diagram, that is a field-valued point of `X` in the sense of Stacks 03BU. If `X` is decent, the
image point `s` of `Spec k ⟶ S` is closed in `S` and the residue field extension `κ(s) ⟶ k` is
algebraic, then the image of `Spec k ⟶ X` is a closed point of `|X|`. Moreover, every closed
point of a decent algebraic space is represented by a closed immersion from the spectrum of a
field.

## Main results

* `AlgebraicGeometry.Space.isClosed_singleton_iff_isClosed_singleton_pointsToScheme`: a
  point of a represented presheaf is closed exactly when the corresponding point of the
  representing scheme is closed.

## Implementation notes

A field-valued point of `X` is exactly the data of the diagram above: the field `k` is
`AlgebraicGeometry.Space.FieldValuedPoint.carrier`, the morphism `Spec k ⟶ S` is its
`toBase`, the morphism `Spec k ⟶ X` is its `value`, and the image point of `|X|` is its
class. The point `s` and the embedding `κ(s) ⟶ k` are the two components of
`AlgebraicGeometry.Scheme.SpecToEquivOfField` applied to `toBase`, which reads a morphism from
the spectrum of a field as a point of the target together with a residue field embedding.

The first statement is given for condition `(α)` of Stacks 03JX,
`AlgebraicGeometry.Space.HasFiniteChartFibersAtEveryPoint`: every étale chart of `X` by an
affine scheme has finite fibres. Every decent algebraic space satisfies it, by
`AlgebraicGeometry.Space.hasFiniteChartFibersAtEveryPoint_of_isDecentSpace`.

## References

* [Stacks Project, Tag 01TE](https://stacks.math.columbia.edu/tag/01TE)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 03H5](https://stacks.math.columbia.edu/tag/03H5)
* [Stacks Project, Tag 03I8](https://stacks.math.columbia.edu/tag/03I8)
* [Stacks Project, Tag 03JS](https://stacks.math.columbia.edu/tag/03JS)
* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03K2](https://stacks.math.columbia.edu/tag/03K2)
* [Stacks Project, Tag 03K5](https://stacks.math.columbia.edu/tag/03K5)
* [Stacks Project, Tag 03PC](https://stacks.math.columbia.edu/tag/03PC)
* [Stacks Project, Tag 07U5](https://stacks.math.columbia.edu/tag/07U5)
* [Stacks Project, Tag 0AHB](https://stacks.math.columbia.edu/tag/0AHB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Closed points of an algebraic space -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A point of a presheaf represented by an object `U` of the big fppf site over `S` is a
closed point exactly when the corresponding point of the scheme underlying `U` is a closed
point. -/
theorem isClosed_singleton_iff_isClosed_singleton_pointsToScheme
    (U : BigFppfOver B S hS) (a : points B S hS (yoneda.obj U)) :
    IsClosed ({a} : Set (points B S hS (yoneda.obj U))) ↔
      IsClosed ({pointsToScheme B S hS U a} :
        Set ((BigFppfOver.toScheme B S hS).obj U)) := by
  rw [← (schemePointsHomeomorph B S hS U).isClosed_image, Set.image_singleton,
    schemePointsHomeomorph_apply]

end AlgebraicGeometry.Space

end
