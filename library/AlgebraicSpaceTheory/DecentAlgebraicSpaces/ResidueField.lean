/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import Preliminaries.Tags.StacksAttribute

/-!
# Residue fields of a decent algebraic space

A point of an algebraic space over `S` is represented by at most one monomorphism from the
spectrum of a field, up to unique isomorphism over the space, and a decent algebraic space
has such a representative at every point. The field of a chosen representative is the
*residue field* of the space at the point.

A morphism of decent algebraic spaces induces a homomorphism of residue fields at every
point: the spectrum of the residue field of the source maps to the target, hence factors
uniquely through the monomorphic representative of the image point. That homomorphism is an
isomorphism exactly when the composite morphism from the spectrum of the source residue
field to the target space is itself a monomorphism.

## Main definitions

* `AlgebraicGeometry.Space.residueFieldRepresentative` is the chosen monomorphic field-valued
  representative of a point of a decent algebraic space, `AlgebraicGeometry.Space.residueField`
  is its field and `AlgebraicGeometry.Space.residueFieldMorphism` its morphism to the space.

## Main results

* `AlgebraicGeometry.Space.residueFieldRepresentative_unique`: a monomorphic field-valued
  representative of a point is unique up to unique isomorphism over the space.

## References

* [Stacks Project, Tag 03K4](https://stacks.math.columbia.edu/tag/03K4)
* [Stacks Project, Tag 0EMW](https://stacks.math.columbia.edu/tag/0EMW)
* [Stacks Project, Tag 0EMX](https://stacks.math.columbia.edu/tag/0EMX)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

add_to_stacks 03K4 "injectivity" AlgebraicGeometry.Space.iso_of_mono_of_point_eq
add_to_stacks 03K4 "surjectivity"
  AlgebraicGeometry.Space.IsDecentSpace.hasMonomorphicFieldRepresentative

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### The residue field at a point -/

/-- The chosen field-valued representative of a point of a decent algebraic space whose morphism
to the space is a monomorphism. -/
@[stacks 0EMW "field-valued monomorphism"]
noncomputable def residueFieldRepresentative (hDecent : IsDecentSpace B S hS X)
    (x : points B S hS X) :
    {p : FieldValuedPoint B S hS X //
      p.class B S hS X = x ∧ Mono (fieldMorphism B S hS X p)} :=
  Classical.indefiniteDescription _
    (IsDecentSpace.hasMonomorphicFieldRepresentative B S hS X hDecent x)

/-- The residue field of a decent algebraic space at a point: the field of the monomorphism from
a field spectrum representing that point. -/
@[stacks 0EMW "residue field"]
noncomputable abbrev residueField (hDecent : IsDecentSpace B S hS X)
    (x : points B S hS X) : Type u :=
  (residueFieldRepresentative B S hS X hDecent x).1.carrier

/-- The monomorphism from the spectrum of the residue field at `x` to the space. -/
noncomputable abbrev residueFieldMorphism (hDecent : IsDecentSpace B S hS X)
    (x : points B S hS X) :
    yoneda.obj ((residueFieldRepresentative B S hS X hDecent x).1.siteObject B S hS X) ⟶ X :=
  fieldMorphism B S hS X (residueFieldRepresentative B S hS X hDecent x).1

/-- A monomorphic field-valued representative of a point of a decent algebraic space is uniquely
isomorphic, over the space, to the chosen one: the residue field is unique up to unique
isomorphism. -/
@[stacks 0EMW "uniqueness"]
theorem residueFieldRepresentative_unique (hX : IsAlgebraicSpace B S hS X)
    (hDecent : IsDecentSpace B S hS X) (x : points B S hS X)
    (q : FieldValuedPoint B S hS X) (hq : q.class B S hS X = x)
    (hmq : Mono (fieldMorphism B S hS X q)) :
    ∃! e : yoneda.obj ((residueFieldRepresentative B S hS X hDecent x).1.siteObject B S hS X) ≅
        yoneda.obj (q.siteObject B S hS X),
      e.hom ≫ fieldMorphism B S hS X q = residueFieldMorphism B S hS X hDecent x := by
  let p := (residueFieldRepresentative B S hS X hDecent x).1
  have := (residueFieldRepresentative B S hS X hDecent x).2.2
  obtain ⟨e, he⟩ := iso_of_mono_of_point_eq B S hS X hX p q
    ((residueFieldRepresentative B S hS X hDecent x).2.1.trans hq.symm)
  have hrel : yoneda.map e.hom ≫ fieldMorphism B S hS X q = fieldMorphism B S hS X p := by
    change yoneda.map e.hom ≫ yonedaEquiv.symm q.value = yonedaEquiv.symm p.value
    rw [yonedaEquiv_symm_naturality_left e.hom X q.value, he]
  refine ⟨yoneda.mapIso e, hrel, fun e' he' ↦ ?_⟩
  exact Iso.ext ((cancel_mono (fieldMorphism B S hS X q)).1 (he'.trans hrel.symm))

end AlgebraicGeometry.Space

end
