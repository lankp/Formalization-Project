/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/RepresentablePermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers

/-!
# Monomorphic field-valued representatives of the points of a scheme

## Main results

* `AlgebraicGeometry.Space.hasMonomorphicFieldRepresentative_yoneda`: every point of a presheaf
  represented by a scheme over `S` is represented by a monomorphism from the spectrum of a field

## References

* [Stacks Project, Tag 03JU](https://stacks.math.columbia.edu/tag/03JU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every point of the presheaf represented by a scheme `T` over `S` is represented by a
monomorphism from the spectrum of a field. -/
theorem hasMonomorphicFieldRepresentative_yoneda (T : BigFppfOver B S hS)
    (z : points B S hS (yoneda.obj T)) :
    HasMonomorphicFieldRepresentative B S hS (yoneda.obj T) z :=
  ⟨schemePointRepresentative B S hS T (pointsToScheme B S hS T z),
    class_schemePointRepresentative_pointsToScheme B S hS T z,
    mono_fieldMorphism_schemePointRepresentative B S hS T _⟩

end AlgebraicGeometry.Space

end
