/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactSurjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# The image of a quasi-compact algebraic space

If `X ⟶ Y` is surjective and `X` is quasi-compact, then `Y` is quasi-compact.

## References

* [Stacks Project, Tag 040W](https://stacks.math.columbia.edu/tag/040W)
* [Stacks Project, Tag 03E3](https://stacks.math.columbia.edu/tag/03E3)
* [Stacks Project, Tag 03E4](https://stacks.math.columbia.edu/tag/03E4)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03ME](https://stacks.math.columbia.edu/tag/03ME)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
* [Stacks Project, Tag 04Z9](https://stacks.math.columbia.edu/tag/04Z9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `X ⟶ Y` be a surjective morphism of algebraic spaces. If `X` is quasi-compact, then so is
`Y`. -/
@[stacks 040W "part (1): quasi-compactness of the target"]
theorem IsQuasiCompactSpace.of_isSurjective {f : X ⟶ Y}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsSurjective B S hS f) (h : IsQuasiCompactSpace B S hS X) :
    IsQuasiCompactSpace B S hS Y :=
  isQuasiCompactSpace_of_compactSpace_points B S hS hY
    (@Function.Surjective.compactSpace _ _ _ _ _ (continuous_pointsMap B S hS f)
      (compactSpace_points_of_isQuasiCompactSpace B S hS hX h) hf)

end AlgebraicGeometry.Space

end
