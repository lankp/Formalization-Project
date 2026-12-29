/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/TwistAcyclicRange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.HigherDirectImage.DimensionShifting
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.TopDegreeVanishing
public import SchemeTheory.CohomologyOfSchemes.MiddleVanishing

/-!
# The twists of projective space that are acyclic for the structure morphism

Let `S` be a scheme, let `n = m + 1 ≥ 1`, let `d` be an integer and let `f : ℙⁿ_S ⟶ S` be the
structure morphism. The display of [Stacks, Tag 01XW] leaves `Rᵠ f_* 𝒪(d)` possibly nonzero only
in the degrees `q = 0`, where the answer is `(𝒪_S[T₀, …, Tₙ])_d`, and `q = n`, where it is the
`𝒪_S`-dual of `(𝒪_S[T₀, …, Tₙ])_{-n-1-d}`. Both of those index sets are empty in the band

`-n ≤ d ≤ -1`,

the first because `d` is negative and the second because `-n - 1 - d` is. So in that band **every**
higher direct image of `𝒪(d)` vanishes: the twist is acyclic for `f_*`. That is the content of
this file; all three cases are already proved, and what is added is their combination into the one
hypothesis that a resolution argument uses.

Together with the dimension-shifting isomorphism of
`library/Preliminaries/HomologicalAlgebra/HigherDirectImage/DimensionShifting.lean` this gives: a
short
exact sequence whose middle term is a twist in that band carries the degree-`q` higher direct image
of its right-hand term isomorphically onto the degree-`(q+1)` higher direct image of its left-hand
term. The Koszul resolution

`0 ⟶ 𝒪(-n-1) ⟶ 𝒪(-n)^{⊕ binom(n+1,n)} ⟶ ⋯ ⟶ 𝒪(-1)^{⊕ (n+1)} ⟶ 𝒪 ⟶ 0`

of the structure sheaf has all of its intermediate terms in that band, which is why its
dimension shifts compute `Rⁿ f_* 𝒪(-n-1)` from `f_* 𝒪`.

The names in the lists below are relative to the
`DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage` namespace.

## Main results

* `isZero_rightDerivedPlus_pushforward_twistOver_of_acyclic`: **`Rᵠ f_* 𝒪(d) = 0` in every degree
  `q`, for `-n ≤ d ≤ -1`**, over an arbitrary base.

## Implementation notes

The three cases are `isZero_rightDerivedPlus_pushforward_twistOver_top_of_lt` at `q = n`, where
`-n ≤ d` is exactly the hypothesis `-n - 1 < d`;
`DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing`
`.isZero_rightDerivedPlus_pushforward_twistOver_zero_of_neg` at `q = 0`, where `d < 0` is the
hypothesis; and
`…MiddleVanishing.isZero_rightDerivedPlus_pushforward_twistOver_of_ne` elsewhere, which needs no
hypothesis on `d` at all. The hypothesis `n ≥ 1` is the one the degree-zero case carries: on
`ℙ⁰_S = S` the two rows of the display coincide and no twist is acyclic.

The middle term of the short exact sequence is given up to isomorphism rather than on the nose,
which is the form a resolution produces it in: the terms of a complex are direct sums, and a
direct sum over a one-element index type is only isomorphic to its summand.

`CategoryTheory.HasDerivedCategory.standard` is installed as a local instance at priority `2000`,
as in the modules whose statements are composed here.

No `stacks` attribute is attached: the vanishing row of [Stacks, Tag 01XW] carries its attribute
on `…MiddleVanishing.isZero_rightDerivedPlus_pushforward_twistOver_of_ne`, and what is below is a
combination of that row with the two already-proved cases of the other two rows.

## References

* [Stacks Project, Tag 01XW](https://stacks.math.columbia.edu/tag/01XW)
* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] HasDerivedCategory.standard

/-- **Every higher direct image of `𝒪(d)` vanishes in the band `-n ≤ d ≤ -1`**, for the structure
morphism `f : ℙⁿ_S ⟶ S` over an arbitrary scheme `S` and for `n = m + 1 ≥ 1`: both rows of the
display of [Stacks, Tag 01XW] that could be nonzero are indexed by an empty set of monomials
there, the degree-zero row because `d < 0` and the degree-`n` row because `-n - 1 - d < 0`. -/
theorem isZero_rightDerivedPlus_pushforward_twistOver_of_acyclic (m : ℕ) (S : Scheme.{u})
    {d : ℤ} (hd₁ : -((m + 1 : ℕ) : ℤ) ≤ d) (hd₂ : d < 0) (q : ℤ) :
    IsZero (((Scheme.Modules.pushforward (projectiveSpaceOver (m + 1) S ↘ S)).rightDerivedPlus
      q).obj (twistOver (m + 1) S d)) := by
  by_cases hq : q = ((m + 1 : ℕ) : ℤ)
  · subst hq
    exact isZero_rightDerivedPlus_pushforward_twistOver_top_of_lt m S (by omega)
  · by_cases hq0 : q = 0
    · subst hq0
      exact MiddleVanishing.isZero_rightDerivedPlus_pushforward_twistOver_zero_of_neg (m + 1)
        (Nat.succ_pos m) S d hd₂
    · exact MiddleVanishing.isZero_rightDerivedPlus_pushforward_twistOver_of_ne (m + 1) S d q
        hq0 hq

end DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

end
