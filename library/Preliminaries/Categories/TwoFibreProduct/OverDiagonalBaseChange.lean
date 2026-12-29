/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/TwoFibreProduct/OverDiagonalBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.Categories.TwoFibreProductOver
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp

/-!
# The diagonal is stable under base change, over a base (Stacks 04YR over `𝒞`)

Fix a base category `𝒞` and 1-morphisms `h : 𝒳 ⥤ 𝒴`, `s : 𝒱 ⥤ 𝒴` of categories over `𝒞`. Write
`𝒰 = 𝒳 ×_𝒴 𝒱` for their 2-fibre product over `𝒞` (`CategoryTheory.TwoFibreProductOver`, Stacks
0040), with projections `r : 𝒰 ⥤ 𝒳` and `g : 𝒰 ⥤ 𝒱`, and form the square

```text
          Δ_{𝒰/𝒱}
    𝒰  ------------>  𝒰 ×_𝒱 𝒰
    |                    |
  r |                    | r × r
    v                    v
    𝒳  ------------>  𝒳 ×_𝒴 𝒳
          Δ_{𝒳/𝒴}
```

whose right-hand leg `r × r` is the functor induced by `r` on both factors. **Stacks 04YR** says
that this square is 2-cartesian: the diagonal of a base change is the base change of the
diagonal. This file proves it in the 2-category of categories *over* `𝒞`.

The absolute version, for Mathlib's `CategoryTheory.Limits.CategoricalPullback` (Stacks 003R), is
`CategoryTheory.Limits.CategoricalPullback.isEquivalence_baseChangeDiagonalComparison` in
`StacksFrontier.CategoryTheory.TwoFibreProduct.DiagonalBaseChange`, and it does **not** give this
one: the comparison isomorphism of an object is arbitrary in the absolute 2-fibre product and
*vertical* in the relative one, and the two notions are inequivalent. This is the same split that
puts the over-`𝒞` form of Stacks 02XE in
`StacksFrontier.CategoryTheory.TwoFibreProduct.OverProdDiagonal` next to its absolute form in
`StacksFrontier.CategoryTheory.TwoFibreProduct.Diagonal`, and this file mirrors that architecture.

## Main results

* `diagonalBaseChangeComparison_comp_fst`, `_comp_snd` and `_comp_structureFunctor`: the two legs
  of the square are `Δ_{𝒰/𝒱}` and `r`, strictly, and the comparison is strictly over `𝒞`.

## Implementation notes

The proof is the one of the absolute case, carried out over `𝒞`. An object of the base change is
a point `(u₁, u₂, ψ)` of `𝒰 ×_𝒱 𝒰`, an object `x` of `𝒳`, and an isomorphism
`(r u₁, r u₂, χ) ≅ (x, x, 𝟙)` of `𝒳 ×_𝒴 𝒳` with `𝒳`-components `a : u₁.x ⟶ x`, `b : u₂.x ⟶ x`.
`CategoryTheory.TwoFibreProductOver.theta` is the isomorphism `u₁ ≅ u₂` of `𝒰` which is
`a ≫ b⁻¹` on `𝒳` and `ψ` on `𝒱`; it collapses the pair, and the comparison functor — which sends
`u` to the diagonal of `u` together with `r u` — is therefore an equivalence, with the first
factor of the `𝒰 ×_𝒱 𝒰`-component as quasi-inverse. The unit is an identity on the nose
(`diagonalBaseChangeComparison_comp_inverse`); all the content is in the counit.

Everything over `𝒞` that the absolute proof gets for free has to be checked here, and in every
case it holds because each ingredient is vertical: the comparison isomorphism of `mapDiag`
(`isHomLift_mapDiagIso`) is a composite of three vertical maps, and `theta` is vertical because
the components of a vertical isomorphism of a 2-fibre product are vertical
(`CategoryTheory.TwoFibreProductOver.isHomLift_a`, `isHomLift_b`). The compatibility square of
`theta` is the comparison square of `e` after cancelling `h b`, and it is the one step that uses
the verticality of `χ`.

One practical point dominates the file. The `𝒳`-components of the structural isomorphism of an
object `e` of the base change have endpoints spelled through `mapDiag` and `diagonal`; those
spellings are definitionally equal to `u₁.x`, `u₂.x` and `x`, but not syntactically so, and the
composite `a ≫ b⁻¹` does not even *typecheck* in the unnormalized spelling, because one factor
ends at `((diagonal hh).obj x).x` and the next starts at `((diagonal hh).obj x).y`.
`baseChangeFstHom`, `baseChangeSndHom`, `baseChangeFstInv` and `baseChangeSndInv` name the four
components with their endpoints spelled directly, and `sndIso` does the same for the structural
isomorphism of an object of `𝒰 ×_𝒱 𝒰`; after that every composite in the file is syntactic and
`rw` and instance search both work. Normalizing the spelling once, rather than relaxing
transparency, is the standard fix for this kind of problem.

No declaration here carries a `@[stacks]` attribute. Stacks 04YR is a lemma of the Categories
chapter, about the (2,1)-category of categories, and its faithful home is therefore the absolute
form `CategoryTheory.Limits.CategoricalPullback.isEquivalence_baseChangeDiagonalComparison`, which
already carries the tag. This is the same convention under which the `@[stacks 02XE]` tag stays on
the absolute form while the over-`𝒞` form in
`StacksFrontier.CategoryTheory.TwoFibreProduct.OverProdDiagonal` is untagged, and under which
`02XC`/`02XD` stay on `.Associativity`/`.Cancellation` rather than on `.OverComposable`/
`.OverComparison`. Tagging this file would claim a tag the absolute statement already covers.

## References

* [Stacks Project, Tag 04YR](https://stacks.math.columbia.edu/tag/04YR)
* [Stacks Project, Tag 0040](https://stacks.math.columbia.edu/tag/0040)
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.TwoFibreProductOver

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {𝒱 : Type u₃} [Category.{v₃} 𝒱] {𝒴 : Type u₄} [Category.{v₄} 𝒴]
  {p𝒳 : 𝒳 ⥤ 𝒞} {p𝒱 : 𝒱 ⥤ 𝒞} {p𝒴 : 𝒴 ⥤ 𝒞} {h : 𝒳 ⥤ 𝒴} {s : 𝒱 ⥤ 𝒴}

/-- `𝒰 = 𝒳 ×_𝒴 𝒱`, the base change of `h` along `s`. -/
local notation "𝒰" => TwoFibreProductOver p𝒳 p𝒱 p𝒴 h s

/-- `𝒟 = 𝒳 ×_𝒴 𝒳`, the target of the diagonal of `h`. -/
local notation "𝒟" => TwoFibreProductOver p𝒳 p𝒳 p𝒴 h h

end CategoryTheory.TwoFibreProductOver

end
