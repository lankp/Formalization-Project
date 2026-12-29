/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Quasi-coherence of the pullback of an algebra sheaf

Let `g : T ⟶ S` be a morphism of schemes and let `A` be a sheaf of commutative `𝒪_S`-algebras
whose underlying module is quasi-coherent. This file reduces quasi-coherence of the
`𝒪_T`-algebra `(algebraPullback g).obj A = g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T` to each of two statements: that
its underlying `𝒪_T`-module is the pullback of the `𝒪_S`-module underlying `A`, and that the
base-change comparison of algebras is invertible at the structure morphism of the relative
spectrum of `A`.

## Main results

* `DCAG.AffineAlgebraEquivalence.isAffineHom_pullback_hom` — the base change of an affine
  morphism, as the structure morphism of the base-changed object over `T`, is affine.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
* [Stacks Project, Tag 01LS](https://stacks.math.columbia.edu/tag/01LS)
* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.AffineAlgebraEquivalence

open DCAG.RelativeSpec

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- The base change along `g : T ⟶ S` of a scheme affine over `S` is affine over `T`. -/
public theorem isAffineHom_pullback_hom {X : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] :
    IsAffineHom ((Over.pullback g).obj (Over.mk f)).hom :=
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g) ‹_›

end DCAG.AffineAlgebraEquivalence

end
