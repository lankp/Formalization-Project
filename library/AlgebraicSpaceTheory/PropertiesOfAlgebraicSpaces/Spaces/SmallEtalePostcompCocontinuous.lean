/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtalePostcompCocontinuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice

/-!
# Composition with an étale morphism is cocontinuous

## Main results

* `AlgebraicGeometry.Space.smallEtalePostcomp_isCocontinuous`: Composition with an étale morphism is
  a cocontinuous functor of the small étale sites.

## References

* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Composition with an étale morphism is a cocontinuous functor of the small étale sites. -/
@[stacks 03LP "cocontinuity"]
instance smallEtalePostcomp_isCocontinuous (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (smallEtalePostcomp B S hS f hf).IsCocontinuous
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1) where
  cover_lift hSv := SmallEtale.smallEtalePostcomp_cover_lift B S hS f hf _ _ hSv

end AlgebraicGeometry.Space

end
