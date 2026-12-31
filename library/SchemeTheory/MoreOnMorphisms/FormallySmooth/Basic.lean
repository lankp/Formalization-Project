/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FormallySmooth/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.RingHom.Smooth
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FormallySmooth.Defs
public import SchemeTheory.MorphismsOfSchemes.Smooth.FormallySmoothScheme

/-!
# Formally smooth morphisms of schemes

A morphism of schemes is formally smooth, `AlgebraicGeometry.FormallySmooth`, when every morphism
to its source from the closed subscheme of a first-order thickening of affine schemes extends,
over the target, to the whole thickening. This file proves the three stability properties of that
condition — closure under composition, under arbitrary base change, and under restriction to
compatible open subschemes — and the affine criterion identifying it with formal smoothness of the
map on global sections.

## Main results

* `AlgebraicGeometry.FormallySmooth.resLE`: formal smoothness is preserved by restriction to
  compatible open subschemes.
* `AlgebraicGeometry.formallySmooth_iff_appTop_formallySmooth`: a morphism of affine schemes is
  formally smooth if and only if its map on global sections is a formally smooth ring
  homomorphism.

## Implementation notes

The base change of `f : X ⟶ S` along `g : S' ⟶ S` is represented by the canonical projection
`CategoryTheory.Limits.pullback.snd f g : X ×[S] S' ⟶ S'`, and the restriction of `f` to opens
`U ≤ f ⁻¹ᵁ V` by `AlgebraicGeometry.Scheme.Hom.resLE`.

`AlgebraicGeometry.FormallySmooth` and `DCAG.Smooth.FormallySmoothScheme` unfold to the same
lifting property, and `DCAG.Smooth.formallySmoothScheme_iff` identifies it with the
ring-theoretic `DCAG.Smooth.FormallySmooth`, which quantifies over surjections of rings with
square-zero kernel instead of over affine thickenings.

## References

* [Stacks Project, Tag 02H1](https://stacks.math.columbia.edu/tag/02H1)
* [Stacks Project, Tag 02H2](https://stacks.math.columbia.edu/tag/02H2)
* [Stacks Project, Tag 02H3](https://stacks.math.columbia.edu/tag/02H3)
* [Stacks Project, Tag 02H4](https://stacks.math.columbia.edu/tag/02H4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Formal smoothness is preserved by restriction to compatible open subschemes. -/
@[stacks 02H3]
theorem FormallySmooth.resLE {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : FormallySmooth f) (U : X.Opens) (V : S.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    FormallySmooth (f.resLE V U hUV) :=
  DCAG.Smooth.formallySmoothScheme_of_formallySmooth
    ((DCAG.Smooth.formallySmooth_of_formallySmoothScheme hf).resLE hUV)

/-- A morphism of affine schemes is formally smooth if and only if its map on global sections is
formally smooth. -/
@[stacks 02H4]
theorem formallySmooth_iff_appTop_formallySmooth
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) :
    FormallySmooth f ↔ f.appTop.hom.FormallySmooth :=
  (DCAG.Smooth.formallySmoothScheme_iff f).trans (DCAG.Smooth.formallySmooth_iff_of_isAffine f)

end AlgebraicGeometry

end
