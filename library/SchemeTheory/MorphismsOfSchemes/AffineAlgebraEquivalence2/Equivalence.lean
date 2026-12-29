/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Faithful
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Full

/-!
# The anti-equivalence of affine schemes and quasi-coherent algebras, up to essential
surjectivity

Let `S` be a scheme. The functor `X ↦ f_* 𝒪_X` from the schemes affine over `S`,
contravariantly, to the quasi-coherent sheaves of commutative `𝒪_S`-algebras is fully faithful;
this file records that, together with the statement that it is an anti-equivalence as soon as it
is essentially surjective.

## Main results

* `equivalenceOfEssSurj`: an essentially surjective fully faithful functor is an equivalence, so
  the anti-equivalence of Stacks Tag 01SA is exactly what essential surjectivity of
  `affineQuasicoherentPushforwardFunctor` adds to the results of this directory.

## Implementation notes

Fullness is `full_affineQuasicoherentPushforwardFunctor` and faithfulness is
`faithful_affineQuasicoherentPushforwardFunctor`. What remains for essential surjectivity is the
identification `(relativeSpecToBase A)_* 𝒪 ≅ A` of algebra sheaves, for the relative spectrum
`relativeSpec A` constructed in `RelativeSpec.lean`; `relativeSpecAffineOver A` is already an
object of `AffineOver S`.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.AffineAlgebraEquivalence

/-- If the functor `X ↦ f_* 𝒪_X` is essentially surjective, then it is the anti-equivalence
between the schemes affine over `S` and the quasi-coherent `𝒪_S`-algebras. -/
public noncomputable def equivalenceOfEssSurj (S : Scheme.{u})
    [(affineQuasicoherentPushforwardFunctor S).EssSurj] :
    (AffineOver S)ᵒᵖ ≌ QuasicoherentAlgebra S :=
  have : (affineQuasicoherentPushforwardFunctor S).IsEquivalence := { }
  (affineQuasicoherentPushforwardFunctor S).asEquivalence

end DCAG.AffineAlgebraEquivalence

end
