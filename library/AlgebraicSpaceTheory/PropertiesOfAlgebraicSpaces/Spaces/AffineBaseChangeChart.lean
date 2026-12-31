/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineBaseChangeChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange

/-!
# Base change of an affine étale chart along an affine morphism

The base change of an affine étale chart of an algebraic space along an affine morphism is an
affine étale chart.

## Main results

* `AlgebraicGeometry.Space.isAffine_smallBaseChange_obj`: affineness of the base change.

## References

* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : Y ⟶ X` be an affine morphism of algebraic spaces over `S`
(`AlgebraicGeometry.Space.IsAffineHom`), and let `Q` be an étale chart of `X` whose scheme is
affine. Then the scheme of the étale chart `Q ×_X Y` of `Y` is affine. -/
theorem isAffine_smallBaseChange_obj {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : yoneda.relativelyRepresentable f.hom) (haff : IsAffineHom B S hS f.hom)
    (Q : SmallEtale B S hS X.1)
    (hQ : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj Q)) :
    IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj
      ((smallBaseChange B S hS f hf).obj Q)) := by
  obtain ⟨W, p, q, hpb⟩ := haff ⟨(SmallEtale.toOver B S hS X.1).obj Q, hQ⟩ Q.1.hom
  have hW : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((BigAffineFppf.inclusion B S hS).obj W)) := W.property
  have e := (BigFppfOver.toScheme B S hS).mapIso
    (yoneda.preimageIso (hpb.isoIsPullback _ _ (hf.isPullback Q.1.hom)))
  change IsAffine ((BigFppfOver.toScheme B S hS).obj (hf.pullback Q.1.hom))
  exact IsAffine.of_isIso e.inv

end AlgebraicGeometry.Space
