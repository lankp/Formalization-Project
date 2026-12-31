/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ResolutionPropertyQuasiAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffine

/-!
# Affine morphisms of algebraic spaces are quasi-affine

## Main results

* `AlgebraicGeometry.Space.isQuasiAffineHom_of_isAffineHom`: an affine morphism of algebraic spaces
  is quasi-affine.

## References

* [Stacks Project, Tag 0GUU](https://stacks.math.columbia.edu/tag/0GUU)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
* [Stacks Project, Tag 03WL](https://stacks.math.columbia.edu/tag/03WL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An affine morphism of algebraic spaces is quasi-affine. -/
@[stacks 0GUU "the reduction of the hypothesis: the affine case of the statement is its
quasi-affine case, an affine morphism of algebraic spaces being quasi-affine"]
theorem isQuasiAffineHom_of_isAffineHom {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : IsAffineHom B S hS f) : IsQuasiAffineHom B S hS f := by
  intro Z g
  obtain ⟨W, p, q, hsq⟩ := hf Z g
  refine ⟨(BigAffineFppf.inclusion B S hS).obj W, ?_,
    ⟨hsq.isoPullback ≪≫ pullbackSymmetry f g⟩⟩
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((BigAffineFppf.inclusion B S hS).obj W)) :=
    W.property
  infer_instance

end AlgebraicGeometry.Space

end
