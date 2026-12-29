/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/AsymptoticRiemannRoch.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Equiv
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.CohomologicalCriterion
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Ample.DescentStep
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Data.Int.Init
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import SchemeTheory.Varieties.TwistedSheaf.EulerPolynomialProper
public import SchemeTheory.Varieties.EulerChar.HilbertPolynomialHighTwist
public import SchemeTheory.Varieties.NumericalIntersections.Positivity
public import Preliminaries.Categories.Equivalence.PowIntertwiner
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Asymptotic Riemann–Roch

[Stacks, Tag 0BJ8]: let `k` be a field, let `X` be a scheme proper over `k` of dimension `d` and
let `𝓛` be an ample invertible `𝒪_X`-module.  Then

`dim_k Γ(X, 𝓛^{⊗ n}) = deg_𝓛(X)/d! ⬝ n^d + lower order terms`,

and the leading coefficient `deg_𝓛(X)/d!` is positive.

The source's proof is "this follows from the definitions, [Stacks, Tag 0BEV] and the vanishing of
higher cohomology [Stacks, Tag 0B5U]".  Spelled out:

* By [Stacks, Tag 0BEM] there is a `p ∈ ℚ[t]`, of degree at most `d`, with
  `p(n) = χ(X, 𝓛^{⊗ n})` for every `n : ℤ`.
* The polynomial `P(n_1, …, n_d) = p(n_1 + ⋯ + n_d)` takes the twisted Euler characteristics
  `χ(X, 𝓛^{⊗ n_1} ⊗ ⋯ ⊗ 𝓛^{⊗ n_d})` as its values, because the twist is `𝓛^{⊗ ∑ n_j}`, and its
  total degree is at most `d`.  So by [Stacks, Tag 0BEP] the self-intersection number
  `(𝓛^d ⬝ X) = deg_𝓛(X)` is the coefficient of `n_1 ⋯ n_d` in `P`, which is `d!` times the
  coefficient of `t^d` in `p`.
* [Stacks, Tag 0B5U] gives an `N` beyond which all the higher cohomology of `𝓛^{⊗ n}` vanishes,
  so there `χ(X, 𝓛^{⊗ n}) = dim_k Γ(X, 𝓛^{⊗ n})`.  Splitting off the leading term of `p` gives
  the formula, with `P = p - (coeff of t^d) ⬝ t^d` as the lower order terms.
* Positivity of `deg_𝓛(X)/d!` is [Stacks, Tag 0BEV].

## Main definitions

* `AlgebraicGeometry.globalSectionsOverField`: `Γ(X, ℱ)` as a vector space over the ground
  field, the degree-zero companion of `AlgebraicGeometry.cohomologyOverField`.

## Implementation notes

**`deg_𝓛(X)` is `deg_𝓛` of `X` as a closed subscheme of itself.**  The degree
`AlgebraicGeometry.degreeWithRespectTo` of [Stacks, Tag 0BEW] is attached to a closed immersion
`i : Z ⟶ X`; the source's `deg_𝓛(X)` is the case `i = 𝟙 X`, which is a closed immersion because
it is an isomorphism.  The twists in the definition of the intersection number are then twists by
`𝓛|_X = (𝟙 X)^*𝓛`, and `AlgebraicGeometry.Scheme.Modules.pullbackId` identifies that with `𝓛`.

**Global sections rather than `H⁰`.**  The source's left-hand side is `dim_k Γ(X, 𝓛^{⊗ n})`, so
that is what is stated; `AlgebraicGeometry.cohomologyOverFieldZeroIso` is the identification with
the degree-zero cohomology that the Euler characteristic is written in, and it is the canonical
one, `CategoryTheory.Functor.rightDerivedZeroIsoSelf` for the left exact functor of sections over
the whole space.

**The lower order terms.**  "l.o.t." is read as a rational polynomial of degree strictly less
than `d`, evaluated at `n`; the zero polynomial is allowed, which is what happens when `d = 0`.
The formula is asserted for all large `n`, which is the force of the source's `n ≫ 0`: it cannot
hold for every `n` because the higher cohomology need not vanish in small degrees.

## References

* [Stacks Project, Tag 0BJ8](https://stacks.math.columbia.edu/tag/0BJ8)
* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 0BEP](https://stacks.math.columbia.edu/tag/0BEP)
* [Stacks Project, Tag 0BEV](https://stacks.math.columbia.edu/tag/0BEV)
* [Stacks Project, Tag 0BEW](https://stacks.math.columbia.edu/tag/0BEW)
* [Stacks Project, Tag 0B5U](https://stacks.math.columbia.edu/tag/0B5U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter
open DCAG.SheafOfModules.Invertible
  (tensorPower tensorPower_zero tensorPower_isInvertible tensorProductIso)

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-! ### Global sections over the ground field -/

/-- **The global sections `Γ(X, ℱ)` of a module on a scheme over `k`, as a `k`-vector space.**
The sections over the whole space are a module over `Γ(X, 𝒪_X)`; restricting scalars along the
structure morphism makes them a `k`-vector space.  This is the degree-zero companion of
`AlgebraicGeometry.cohomologyOverField`, which derives the same functor. -/
@[ega "I 2.2.5" "field base"]
public noncomputable def globalSectionsOverField (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).obj
    ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).obj F)

end AlgebraicGeometry

end
