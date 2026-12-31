/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints

/-!
# Residue fields of a decent algebraic space

A point of a decent algebraic space is represented by a monomorphism from the spectrum of a field,
which is unique up to unique isomorphism.  Its field is the residue field of the space at the point.

## Main definitions

* `AlgebraicGeometry.Space.residueFieldRepresentative`: the chosen monomorphic representative.
* `AlgebraicGeometry.Space.residueField`: its field.
* `AlgebraicGeometry.Space.residueFieldMorphism`: its morphism to the space.

## Main results

* `AlgebraicGeometry.Space.residueFieldRepresentative_unique`: the uniqueness.

## References

* [Stacks Project, Tag 03K4](https://stacks.math.columbia.edu/tag/03K4)
* [Stacks Project, Tag 0EMW](https://stacks.math.columbia.edu/tag/0EMW)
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

/-- A field-valued representative of a point of a decent algebraic space whose morphism to the
space is a monomorphism. -/
@[stacks 0EMW "field-valued monomorphism"]
noncomputable def residueFieldRepresentative (hDecent : IsDecentSpace B S hS X)
    (x : points B S hS X) :
    {p : FieldValuedPoint B S hS X //
      p.class B S hS X = x ∧ Mono (fieldMorphism B S hS X p)} :=
  Classical.indefiniteDescription _
    (IsDecentSpace.hasMonomorphicFieldRepresentative B S hS X hDecent x)

/-- The residue field of a decent algebraic space at a point: the field of the monomorphism that
represents the point. -/
@[stacks 0EMW "residue field"]
noncomputable abbrev residueField (hDecent : IsDecentSpace B S hS X)
    (x : points B S hS X) : Type u :=
  (residueFieldRepresentative B S hS X hDecent x).1.carrier

/-- The monomorphism from the spectrum of the residue field at `x` to the space. -/
noncomputable abbrev residueFieldMorphism (hDecent : IsDecentSpace B S hS X)
    (x : points B S hS X) :
    yoneda.obj ((residueFieldRepresentative B S hS X hDecent x).1.siteObject B S hS X) ⟶ X :=
  fieldMorphism B S hS X (residueFieldRepresentative B S hS X hDecent x).1

/-- A monomorphic field-valued representative of a point of a decent algebraic space is isomorphic
over the space to the chosen one, by a unique isomorphism. -/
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
