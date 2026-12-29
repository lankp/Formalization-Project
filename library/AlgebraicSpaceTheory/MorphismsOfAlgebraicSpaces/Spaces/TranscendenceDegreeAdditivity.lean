/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TranscendenceDegreeAdditivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Preliminaries.Categories.Pullback
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart

/-!
# Transcendence degree through a locally quasi-finite morphism

Let `X → Y → Z` be morphisms of algebraic spaces over a scheme `S`, let `x` be a point of
`X` and let `y`, `z` be its images. Stacks 06RX says that if `X → Y` is locally quasi-finite
and `Y → Z` is locally of finite type, then the transcendence degree of `x/z` equals the
transcendence degree of `y/z`.

## Main definitions

No new definitions are introduced.

## Implementation notes

The source reads both degrees off one commuting diagram `U → V → W` of étale scheme charts
over `X → Y → Z`. Such a diagram is produced by applying Stacks 02X1
(`AlgebraicGeometry.Space.exists_surjective_etale_presentation_lift`) twice to a scheme atlas
of `Z`, and the point of `U` over `x` exists because the resulting chart of `X` is surjective,
which is surjectivity on the point sets of Tag 03BU by Stacks 03H5
(`AlgebraicGeometry.Space.presheafSurjective_iff_isSurjective_yoneda`). Both degrees are then
numbers read off that single chart by
`AlgebraicGeometry.Space.hasTranscendenceDegreeAt_pointsMap_iff`, so no further étale locality
argument is needed here; the chart independence it rests on is Tag 04NK.

What remains is the scheme-level computation. Where the source invokes Morphisms, Lemma 29.21.5
(Tag 01TG) to see that the residue field extension `κ(v) ⊂ κ(u)` is finite, this file uses
Tag 01TF in the form `AlgebraicGeometry.isClosed_asFiber_iff_finite_residueField`, applied to
the clopen fibre singleton of a locally quasi-finite morphism; the conclusion then follows from
additivity of transcendence degree in a tower (Tag 030H, `trdeg_add_eq`) and the vanishing of
the transcendence degree of a finite, hence algebraic, extension.

The hypothesis that `Y → Z` is locally of finite type is retained from the source. It is not
used: Tag 04NM defines the relative transcendence degree for an arbitrary morphism, and the
source's proof appeals only to local quasi-finiteness of `X → Y`.

The composite chart morphism is `α ≫ β`, whose underlying scheme morphism is only
*propositionally* equal to the composite of the two underlying scheme morphisms, so the
scheme-level lemma carries that equation as a hypothesis rather than assuming the composite
shape.

## References

* [Stacks Project, Tag 01TF](https://stacks.math.columbia.edu/tag/01TF)
* [Stacks Project, Tag 030H](https://stacks.math.columbia.edu/tag/030H)
* [Stacks Project, Tag 04NM](https://stacks.math.columbia.edu/tag/04NM)
* [Stacks Project, Tag 06RX](https://stacks.math.columbia.edu/tag/06RX)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The residue field of the source of a morphism of schemes which is locally of finite type
and locally quasi-finite is a finite extension of the residue field of the image point. This is
the ring-theoretic content of Tag 01TG, obtained here from Tag 01TF: the point is isolated in
its fibre, so its fibre singleton is clopen. -/
private theorem finite_residueField_of_locallyQuasiFinite {U V : Scheme.{u}} (p : U ⟶ V)
    [LocallyOfFiniteType p] [LocallyQuasiFinite p] (u : U) :
    letI : Algebra (V.residueField (p u)) (U.residueField u) :=
      (p.residueFieldMap u).hom.toAlgebra
    Module.Finite (V.residueField (p u)) (U.residueField u) :=
  (isClosed_asFiber_iff_finite_residueField p u).mp
    ((p.quasiFiniteAt u).isClopen_singleton_asFiber.isClosed)

/-- The residue field of the source of a morphism of schemes which is locally of finite type
and locally quasi-finite is a finite extension of the residue field of the image point. This is
the ring-theoretic content of Tag 01TG, obtained here from Tag 01TF: the point is isolated in
its fibre, so its fibre singleton is clopen. -/
alias finite_residueField_of_locallyQuasiFinite' := finite_residueField_of_locallyQuasiFinite

end AlgebraicGeometry

end
