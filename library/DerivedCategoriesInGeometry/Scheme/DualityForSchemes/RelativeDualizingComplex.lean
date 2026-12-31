/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizingComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Opens that contain the diagonal as a closed subscheme

Let `f : X ⟶ S` be a morphism of schemes.  The relative diagonal factors through an open `W ⊆ X ×_S
X` as a closed immersion `X ⟶ W`.  Such opens occur in the definition of a relative dualizing
complex, [Stacks, Tag 0E2T].

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.DiagonalOpen`: an open `W` with this factorization.
* `AlgebraicGeometry.Scheme.Hom.DiagonalOpen.proj`: the first projection `W ⟶ X`.

## References

* [Stacks Project, Tag 0E2T](https://stacks.math.columbia.edu/tag/0E2T)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- An open `W ⊆ X ×_S X` through which the relative diagonal factors as a closed immersion `X ⟶
W`. -/
structure DiagonalOpen where
  /-- The open subscheme `W` of `X ×_S X`. -/
  W : Scheme.{u}
  /-- The open immersion exhibiting `W` as an open of `X ×_S X`. -/
  ι : W ⟶ Limits.pullback f f
  /-- `ι` is an open immersion. -/
  isOpenImmersion : IsOpenImmersion ι
  /-- The factorization `Δ : X ⟶ W` of the relative diagonal. -/
  diag : X ⟶ W
  /-- `Δ` is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion diag
  /-- `Δ` followed by the open immersion is the relative diagonal of `f`. -/
  fac : diag ≫ ι = Limits.pullback.diagonal f

namespace DiagonalOpen

variable {f} (D : DiagonalOpen f)

/-- The first projection `W ⟶ X`. -/
abbrev proj : D.W ⟶ X := D.ι ≫ Limits.pullback.fst f f

end DiagonalOpen

end AlgebraicGeometry.Scheme.Hom

end
