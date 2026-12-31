/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeSpecBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraFullness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraFaithful
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecConstruction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeSpecPointsSheaf

/-!
# The relative spectrum of a bounded quasi-coherent algebra

Let `X` be an algebraic space over a scheme `S` and `𝒜` a quasi-coherent sheaf of commutative
`𝒪_X`-algebras. The relative spectrum `π : \underline{Spec}_X(𝒜) ⟶ X` is the algebraic space affine
over `X` with `π_* 𝒪 ≅ 𝒜` ([Stacks, Tag 081W]). This file constructs it in the big fppf site of `X`
when `𝒜` has fewer than `B.cutoff` sections over every étale chart
(`AlgebraicGeometry.Space.AlgebraSheaf.SectionsBelowCutoff`).

## Main definitions

* `AlgebraicGeometry.Space.boundedRelativeSpec`: the relative spectrum `\underline{Spec}_X(𝒜)` as
  an algebraic space affine over `X`, with functor of points
  `AlgebraicGeometry.Space.relativeSpecPoints 𝒜`.
* `AlgebraicGeometry.Space.pushforwardAlgebraBoundedRelativeSpecIso`: the identification
  `π_* 𝒪_{\underline{Spec}_X(𝒜)} ≅ 𝒜`.

## Implementation notes

The direct image of an affine morphism in the site satisfies the size condition, so no algebra that
has a relative spectrum in the site is excluded.  For an arbitrary quasi-coherent algebra the
construction is applied over an enlargement of the site.

## References

* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X : AlgebraicSpaces B S hS}

/-- **The relative spectrum of a bounded algebra**: for a quasi-coherent `𝒪_X`-algebra `𝒜` with
fewer than `B.cutoff` sections over every étale chart, the algebraic space `\underline{Spec}_X(𝒜)`
affine over `X` whose points with values in `T` are the pairs of a point `x ∈ X(T)` and a morphism
`𝒜 ⟶ x_* 𝒪_T` of `𝒪_X`-algebras. -/
def boundedRelativeSpec (A : QuasicoherentAlgebra B S hS X)
    (hA : AlgebraSheaf.SectionsBelowCutoff B S hS A.obj) : AffineOver B S hS X :=
  relativeSpecAffineOverOf B S hS A.obj hA (isSheaf_relativeSpecPoints B S hS A.obj) A.property

/-- **The direct image of the structure sheaf of `\underline{Spec}_X(𝒜)` is `𝒜`.** -/
def pushforwardAlgebraBoundedRelativeSpecIso (A : QuasicoherentAlgebra B S hS X)
    (hA : AlgebraSheaf.SectionsBelowCutoff B S hS A.obj) :
    pushforwardAlgebra B S hS (boundedRelativeSpec B S hS A hA).obj ≅ A.obj :=
  pushforwardAlgebraRelativeSpecAffineOverOfIso B S hS A.obj hA
    (isSheaf_relativeSpecPoints B S hS A.obj) A.property

end AlgebraicGeometry.Space

end
