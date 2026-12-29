/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentPushforwardExactSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-coherence of the direct image from the exact sequence of an étale presentation

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`.  Stacks 03M9 asserts that if `f` is quasi-compact and quasi-separated then the direct
image `f_*` carries quasi-coherent `𝒪_X`-modules to quasi-coherent `𝒪_Y`-modules.  The source's
proof reduces to an affine base and there exhibits `f_*F` as the kernel of a morphism of two
direct images along étale charts, which are quasi-coherent, and then appeals to stability of
quasi-coherence under kernels.

That last appeal is Stacks 03M1, clause (3), and it is now available on the small étale site of
an algebraic space without any hypothesis: it follows from Descent, Proposition 03DX (2), which
is formalized as `AlgebraicGeometry.Space.isQuasicoherentOnSite_iff_isCartesianOnAffineCharts`.
This file records that, and feeds it to the affine-base reduction of
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction`, so
that the whole
residue of Stacks 03M9 becomes the exact sequence of Stacks 03M8 with quasi-coherent outer terms.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_of_quasicoherent`: **the kernel of a
  morphism of quasi-coherent `𝒪_F`-modules on an algebraic space is quasi-coherent**, with no
  hypothesis.
* `AlgebraicGeometry.Space.isClosedUnderKernels_quasicoherentSheaves_smallEtale`: the same in the
  shape `CategoryTheory.ObjectProperty.IsClosedUnderKernels`, which is the form carried as an
  undischarged hypothesis elsewhere in this directory.

## Implementation notes

Stacks 03M9 itself, with no hypothesis beyond the source's, is
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_of_qcqs` in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/QuasicoherentPushforwardQcqs.lean`,
which carries the
attribute.  The statement here names the input that route avoids: the exact sequence of
Stacks 03M8 over the affine charts of the target, with its two outer terms quasi-coherent.
Nothing else of the source's argument is assumed — the reduction to
an affine base, the quasi-compactness and quasi-separatedness of the base-changed morphism and
the kernel clause of Stacks 03M1 are all discharged.  What Stacks 03M8 still needs in this
development is recorded in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/PushforwardPresentationExact.lean`,
which proves the
equalizer diagram on sections and withholds the tag, and quasi-coherence of its outer terms needs
Descent, Proposition 03LC, part (3) read on a small étale site.

The residual hypothesis is phrased with an isomorphism onto `CategoryTheory.Limits.kernel` rather
than with a limiting kernel fork, because quasi-coherence is invariant under isomorphism and the
chosen kernel is the only one the closure statement mentions; a caller holding a fork obtains the
isomorphism from `CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso`.

The module universe is the universe `u` of the schemes, as for every statement about
`AlgebraicGeometry.Space.modulePushforward`; Descent, Proposition 03DX (2) is proved at that
universe too, which is what makes the kernel clause unconditional here.

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The kernel clause of Stacks 03M1 on an algebraic space -/

/-- **The kernel of a morphism of quasi-coherent `𝒪_F`-modules is quasi-coherent.**

This is `AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_of_isCartesian` with its hypothesis
`h03DX` discharged by Descent, Proposition 03DX (2) for the small étale site of an algebraic
space. -/
theorem isQuasicoherentOnSite_kernel_of_quasicoherent
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    {M N : Modules.{u, u} B S hS F hF} (φ : M ⟶ N)
    [M.IsQuasicoherentOnSite] [N.IsQuasicoherentOnSite] :
    (kernel φ).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_kernel_of_isCartesian B S hS F hF φ
    (isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS F hF)

/-- **Quasi-coherence of `𝒪_F`-modules is closed under kernels.**  The shape
`CategoryTheory.ObjectProperty.IsClosedUnderKernels` of
`AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_of_quasicoherent`, which is the form in
which the closure is carried as a hypothesis elsewhere in this development. -/
alias isClosedUnderKernels_quasicoherentSheaves_smallEtale :=
  isClosedUnderKernels_quasicoherentSheaves_schemeUniverse

end AlgebraicGeometry.Space

end
