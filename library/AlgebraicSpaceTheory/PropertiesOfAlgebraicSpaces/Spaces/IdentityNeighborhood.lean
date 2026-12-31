/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleLocalRingFieldSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The identity chart of a representable algebraic space

## Main definitions

* `AlgebraicGeometry.Space.yonedaIdentityNeighborhood`: a scheme as an étale neighbourhood of its
  geometric points.

## References

* [Stacks Project, Tag 04JY](https://stacks.math.columbia.edu/tag/04JY)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The identity of a scheme $X$ as an étale neighbourhood of a geometric point of the algebraic
space it represents. -/
@[stacks 04JY "the identity chart of a representable algebraic space"]
abbrev yonedaIdentityNeighborhood (X : BigFppfOver B S hS)
    (w : GeometricPoint B S hS (yoneda.obj X)) : SmallEtaleNeighborhood w :=
  { chart := ⟨CostructuredArrow.mk (𝟙 (yoneda.obj X)),
      (isEtale_iff_presheaf_of_yoneda B S hS (𝟙 (yoneda.obj X))).mp
        (fun _ _ hφ ↦ by simpa using hφ)⟩
    point := w.val.value
    point_comp := rfl }

end AlgebraicGeometry.Space
