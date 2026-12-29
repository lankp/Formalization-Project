/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierDerivedSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
public import SchemeTheory.Divisors.CanonicalSectionRegular
public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import SchemeTheory.Divisors.NormalSheaf
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit


/-!
# Derived sheaf Hom along an effective Cartier divisor

Let `X` be a scheme and `D ⊆ X` an effective Cartier divisor, with closed immersion
`i : D ⟶ X`, ideal sheaf `ℐ_D`, associated invertible sheaf `𝒪_X(D) = ℐ_D^∨` and normal sheaf
`𝒩 = i^* 𝒪_X(D)`. [Stacks, Tag 0B4B](https://stacks.math.columbia.edu/tag/0B4B) asserts that
there is a canonical isomorphism

`R ℰom(𝒪_D, 𝒪_X) = 𝒩[-1]` in `D(𝒪_D)`,

where `R ℰom(𝒪_D, -) : D(𝒪_X) ⥤ D(𝒪_D)` is the right adjoint of derived pushforward of
[Stacks, Tag 0A76] — derived sheaf Hom *with exact support*, not the derived internal Hom on
`X` — and `[-1]` is the cohomological shift that places `𝒩` in degree `1`.

This file constructs the canonical comparison morphism `𝒩[-1] ⟶ R ℰom(𝒪_D, 𝒪_X)` of that
assertion, with a body and no choices, together with the canonical map

`Li^*K ⊗^L_{𝒪_D} 𝒩[-1] ⟶ R ℰom(𝒪_D, K)` in `D(𝒪_D)`

of [Stacks, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4) that it feeds: the comparison
morphism tensored with `Li^*K`, followed by the canonical map (48.14.1.1) of
[Stacks, Tag 0B4C]. That the two maps are isomorphisms is
`DCAG.Divisors.isIso_normalSheafShiftToDerivedSheafHomExactSupport` and
`DCAG.Divisors.isIso_normalTensorDerivedSheafHomMap`, proved in files importing this one.

## The canonical map

The source identifies `𝒩` as `i^* 𝒪_X(D)` and `D` as the zero scheme of the canonical section
`1_D` of `𝒪_X(D)`, so the normal short exact sequence

`0 ⟶ 𝒪_X ⟶ 𝒪_X(D) ⟶ i_* 𝒩 ⟶ 0`

is [Stacks, Tag 0C6K] at the regular section `1_D`
(`AlgebraicGeometry.shortExact_zeroScheme_of_isRegularSection`,
`DCAG.Divisors.zeroScheme_canonicalSection`, `DCAG.Divisors.canonicalSection_isRegular`);
this is `DCAG.Divisors.normalShortComplex_shortExact` below.

Its connecting morphism in `D(𝒪_X)` is a morphism `i_* 𝒩 ⟶ 𝒪_X⟦1⟧`, equivalently a morphism
`i_*(𝒩[-1]) ⟶ 𝒪_X`, and the adjunction `Ri_* ⊣ R ℰom(𝒪_D, -)` of [Stacks, Tag 0A76] turns the
latter into `𝒩[-1] ⟶ R ℰom(𝒪_D, 𝒪_X)`. Nothing is chosen along the way: the connecting
morphism of a short exact sequence is Mathlib's `ShortComplex.ShortExact.singleδ`, pushforward
is exact so `Ri_*` is `Functor.mapDerivedCategory`, and the three identifications used to move
`i_*(𝒩[-1])` onto `(i_* 𝒩)⟦-1⟧` are the shift isomorphism of the single functors, the
`CommShift` of `Functor.mapDerivedCategory` and `Functor.mapDerivedCategorySingleFunctor`.

## Main definitions

* `DCAG.Divisors.normalShortComplex`: the short complex `0 ⟶ 𝒪_X ⟶ 𝒪_X(D) ⟶ i_* 𝒩 ⟶ 0`.

## Main results

* `DCAG.Divisors.normalShortComplex_shortExact`: the normal sequence is short exact.

## Implementation notes

The comparison morphism is *defined* as an adjunct on the `D` side, so a computation on `X` sees
it only through the counit of [Stacks, Tag 0A76]. That counit is the isomorphism of
[Stacks, Tag 0A77] followed by the map `R ℰom_{𝒪_X}(i_* 𝒪_D, K) ⟶ K` induced by the unit
`𝒪_X ⟶ i_* 𝒪_D`, which is the triangle of [Stacks, Tag 0B6M],
`…derivedModulePushforwardDerivedSheafHomExactSupportIso_hom_comp_derivedEvaluationAtOne`. The
source proves that the comparison morphism is an isomorphism by applying `i_*`, which is exact
and fully faithful ([Stacks, Tag 08KS]), and computing `R ℰom_{𝒪_X}(i_* 𝒪_D, 𝒪_X)` from the
ideal sequence `0 ⟶ ℐ_D ⟶ 𝒪_X ⟶ i_* 𝒪_D ⟶ 0` (`DCAG.IdealSheafSequence.divisorIdeal_shortExact`).

## References

* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)
* [Stacks Project, Tag 0B4B](https://stacks.math.columbia.edu/tag/0B4B)
* [Stacks Project, Tag 0B4C](https://stacks.math.columbia.edu/tag/0B4C)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 0A77](https://stacks.math.columbia.edu/tag/0A77)
* [Stacks Project, Tag 0B3P](https://stacks.math.columbia.edu/tag/0B3P)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 08I0](https://stacks.math.columbia.edu/tag/08I0)
* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite RingedSpaceModuleAdjunction

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]

/-! ### The normal short exact sequence -/

/-- The normal short complex `0 ⟶ 𝒪_X ⟶ 𝒪_X(D) ⟶ i_*(i^* 𝒪_X(D)) ⟶ 0` of an effective Cartier
divisor: the first map is multiplication by the canonical section `1_D` of `𝒪_X(D)`, the second
the unit of the pullback–pushforward adjunction along the closed immersion of `D`.

It is short exact by `DCAG.Divisors.normalShortComplex_shortExact`. -/
def normalShortComplex : ShortComplex X.Modules :=
  ShortComplex.mk ((divisorSheaf D).unitHomEquiv.symm (canonicalSection' D))
    ((Scheme.Modules.pullbackPushforwardAdjunction D.subschemeι).unit.app (divisorSheaf D))
    (by
      have h := AlgebraicGeometry.section_comp_unit_zeroScheme_eq_zero X (divisorSheaf D)
        (canonicalSection' D)
      rw [zeroScheme_canonicalSection D] at h
      exact h)

/-- **The normal short exact sequence of an effective Cartier divisor,**
`0 ⟶ 𝒪_X ⟶ 𝒪_X(D) ⟶ i_*(i^* 𝒪_X(D)) ⟶ 0`.

`D` is the zero scheme of the canonical section `1_D` of `𝒪_X(D)`
(`DCAG.Divisors.zeroScheme_canonicalSection`) and `1_D` is a regular section
(`DCAG.Divisors.canonicalSection_isRegular`, [Stacks, Tag 01X0]), so this is the second
assertion of [Stacks, Tag 0C6K] at `1_D`. -/
theorem normalShortComplex_shortExact : (normalShortComplex D).ShortExact := by
  have h := AlgebraicGeometry.shortExact_zeroScheme_of_isRegularSection X (divisorSheaf D)
    (canonicalSection' D) (canonicalSection_isRegular D)
  rw [zeroScheme_canonicalSection D] at h
  exact h.2

/-! ### The canonical comparison morphism of Tag 0B4B -/

/-- The closed immersion of an effective Cartier divisor, bundled as a closed quotient
morphism of ringed spaces, which is the form the adjunction of [Stacks, Tag 0A76] consumes.
This is `DCAG.ClosedImmersion.closedQuotientOfClosedImmersion` at `D.subschemeι`. -/
abbrev closedQuotient : ClosedQuotientMorphismOfRingedSpaces.{u} :=
  DCAG.ClosedImmersion.closedQuotientOfClosedImmersion D.subschemeι

end DCAG.Divisors

end
