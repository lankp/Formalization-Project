/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/SquareZeroExtensionDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomFinite
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
public import Preliminaries.DerivedCategories.Elementary

/-!
# The complex `⨁ₙ Mₙ[n]` over `k[x][ε]` and its derived Hom out of `k[x]`

Let `k` be a field, `A = k[x][ε]` with `ε² = 0`, `B = A/(ε) = k[x]` and `Mₙ = A/(ε, xⁿ)`. The
example [Stacks, Tag 0A9M] considers the object `K = ⨁ₙ Mₙ[n]` of `D(A)` and computes
`H⁰(RHom(B, K))`. This file carries out that computation in the derived category of modules, at
an arbitrary chosen model of the derived categories involved:

* the canonical map from the direct sum `K = ⨁ₙ Mₙ₊₁[n+1]` to the direct product `∏ₙ Mₙ₊₁[n+1]`
  is an isomorphism in `D(A)` (by [Stacks, Tag 0A5L] and [Stacks, Tag 07KC], every cohomology
  object of either side is the cohomology of a single summand);
* each cohomology module of `K` is a finite `A`-module annihilated by a power of `x`;
* `H⁰(RHom(B, K)) = Ext⁰_A(B, K) = ∏ₙ Ext^{n+1}_A(B, Mₙ₊₁) = ∏ₙ Mₙ₊₁` as `A`-modules, using
  [Stacks, Tag 0A71] for the first equality, `K = ∏` for the second and the periodic resolution
  of `B` (`DCAG.SquareZeroExt.coefficientModule_ext`) for the third.

The summand `M₀ = 0` of the source is dropped, so the sum is indexed by `n + 1` for `n : ℕ`.

## References

* [Stacks Project, Tag 0A9M](https://stacks.math.columbia.edu/tag/0A9M)
* [Stacks Project, Tag 0A5L](https://stacks.math.columbia.edu/tag/0A5L)
* [Stacks Project, Tag 07KC](https://stacks.math.columbia.edu/tag/07KC)
* [Stacks Project, Tag 0A71](https://stacks.math.columbia.edu/tag/0A71)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace DCAG.SquareZeroExt

section General

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The cohomology of `M[0]` vanishes in every degree `q ≠ 0`. -/
theorem isZero_homology_singleFunctor (M : C) {q : ℤ} (hq : q ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor C q).obj
      ((DerivedCategory.singleFunctor C 0).obj M)) := by
  rcases lt_or_gt_of_ne hq with hq | hq
  · exact DerivedCategory.isZero_of_isGE _ 0 q hq
  · exact DerivedCategory.isZero_of_isLE _ 0 q hq

end General

variable (k : Type u) [Field k]


end DCAG.SquareZeroExt

end
