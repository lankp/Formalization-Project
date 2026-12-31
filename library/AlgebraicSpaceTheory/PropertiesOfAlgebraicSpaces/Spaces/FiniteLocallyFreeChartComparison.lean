/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteLocallyFreeChartComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice

/-!
# The slice of the small étale ringed site at a chart

For an étale morphism `f : X ⟶ Y` of algebraic spaces and an étale chart `V` of `X`, postcomposition
with `f` identifies the slice of the small étale ringed site of `X` at `V` with the slice of that of
`Y` at the composite chart (Stacks 04M0, slice form).

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingedSitePostcomp`: postcomposition with `f`.
* `AlgebraicGeometry.Space.smallEtaleRingedSitePostcompOverEquivalence`: the equivalence of slices.

## References

* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03ZV](https://stacks.math.columbia.edu/tag/03ZV)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The slice comparison of Stacks 04M0 on the small étale ringed sites -/

/-- Postcomposition with an étale morphism `f : X ⟶ Y`, between the categories of the small étale
ringed sites. -/
noncomputable abbrev smallEtaleRingedSitePostcomp (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (smallEtaleRingedSite B S hS X.1 X.2).C ⥤ (smallEtaleRingedSite B S hS Y.1 Y.2).C :=
  smallEtalePostcomp B S hS f hf

/-- Postcomposition with an étale morphism `f : X ⟶ Y` is an equivalence of the slice of the small
étale ringed site of `X` at a chart `V` with the slice of that of `Y` at the composite chart (Stacks
04M0, slice form). -/
noncomputable def smallEtaleRingedSitePostcompOverEquivalence (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    Over V ≌ Over ((smallEtaleRingedSitePostcomp B S hS f hf).obj V) :=
  SmallEtale.postcompOverEquivalence B S hS f hf V

/-- The equivalence of slices is continuous. -/
instance smallEtaleRingedSite_isContinuous_postcompOverEquivalence_functor (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).functor.IsContinuous
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over V)
      ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)) :=
  SmallEtale.isContinuous_overPostcomp B S hS f hf V

/-- The inverse of the equivalence of slices is continuous. -/
instance smallEtaleRingedSite_isContinuous_postcompOverEquivalence_inverse (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).inverse.IsContinuous
      ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V))
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over V) :=
  SmallEtale.isContinuous_postcompOverInverse B S hS f hf V

end AlgebraicGeometry.Space
