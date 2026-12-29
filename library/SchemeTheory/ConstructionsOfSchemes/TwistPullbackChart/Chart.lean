/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistPullbackChart/Chart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Basic
public import SchemeTheory.ConstructionsOfSchemes.SectionsToProjectiveSpace.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistInvertibleOverBase.Basic

/-!
# `g ^* 𝒪(1)` is free of rank one on every chart of a pinned morphism to `ℙⁿ_ℤ`

The twist half of [Stacks, Tag 01NE] — `DCAG.AmpleImmersionReduction.TwistPullback`, the first
of the four named inputs of [Stacks, Tag 01VS] — asks for an isomorphism
`M ≅ p ^* 𝒪(1)` for a morphism `p : X ⟶ ℙⁿ_S` pinned on each chart `X_{sᵢ}` by a generating
family `s` of global sections of an invertible `M`. This file does the `𝒪(1)` side of that
comparison: it produces, from the pinning alone, a trivialization of `g ^* 𝒪(1)` over each chart.

## What the pinning is used for

Nothing in `library/SchemeTheory/ConstructionsOfSchemes/TwistInvertibleOverBase/Basic.lean` — which
made
both sides of the comparison invertible, and so reduced the obligation from an isomorphism to a
single epimorphism — uses the pinning hypothesis. This file is where it is consumed, and it is
consumed twice over:

* the pinned restriction `(X_{sᵢ}).ι ≫ g` is the morphism of the ratio family `sₖ/sᵢ`, whose
  `i`-th member is `1`, so by `DCAG.SectionsToProjectiveSpace.preimage_basicOpen` and
  `AlgebraicGeometry.Scheme.basicOpen_one` the preimage of the standard chart `D₊(Tᵢ)` is all of
  `X_{sᵢ}`. That is `DCAG.TwistPullbackChart.range_subset_chart`, and it is what lets `g`
  restricted to the chart be *factored* through `D₊(Tᵢ)`.
* the factorization is then fed to
  `DCAG.AlgebraicGeometry.ProjTwistMono.restrictPullbackIsoUnit`, which carries a
  trivialization of a module on a target open back along an arbitrary morphism.

## The trivialization of `𝒪(1)` on `D₊(Tᵢ)`

`DCAG.AlgebraicGeometry.ProjTwistMono.pullbackTwistIsoUnit` trivializes `𝒪(n)` on `D₊(p q)`
for `p` homogeneous of degree `e + 1` and `q` of degree `e`, for **every** integer `n`, with no
divisibility condition — the trivializing section being `(p/q)ⁿ`. Its own file applies it only
to the degree-one ratio locus of a graded homomorphism.
`DCAG.TwistPullbackChart.degreeOnePullbackTwistIsoUnit` is the case `q = 1`, `e = 0`, which is
the standard-open statement: on `D₊(p)` for `p` of degree one, every `𝒪(n)` is the unit module.
`DCAG.TwistPullbackChart.twistIsoUnitOnChart` is that at `𝒜 = ℤ[T₀, …, Tₙ]`, `p = Tᵢ`, `n = 1`.

## Main results

* `DCAG.TwistPullbackChart.range_subset_chart`: a spanning family one of whose members is `1`
  has its morphism to `ℙⁿ_ℤ` landing set-theoretically inside the matching standard chart.
* `DCAG.TwistPullbackChart.range_comp_subset_chart`,
  `DCAG.TwistPullbackChart.chartFactor_fac`: the factorization and its defining identity.

## What is not done, exactly

The companion half — a trivialization of `M` itself over `X_{sᵢ}` in the `restrictFunctor`
spelling — is **not** here, and neither is the comparison of the two. The mathematics left is one
proposition, and it is the transition-cocycle comparison:

> for `i j`, the two trivializations of `g ^* 𝒪(1)` over `X_{sᵢ} ∩ X_{sⱼ}` coming from
> `pullbackTwistRestrictIsoUnitChart` at `i` and at `j` differ by the unit
> `DCAG.ProjectiveFromSections.ratio s i j`.

That is the only input `DCAG.AmpleImmersionReduction.TwistPullback` still needs, because
everything else is available: `M`'s own transitions are `ratio` by
`DCAG.ProjectiveFromSections.ratio_cocycle`, a compatible family of morphisms of
`Scheme.Modules` over an open cover glues by
`DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover`, and an
epimorphism between the two invertible modules is already enough by
`DCAG.TwistInvertibleOverBase.nonempty_iso_of_epi_pullback_twistingSheaf`. The pullback of the
degree-zero fraction `Tⱼ/Tᵢ` along the chart morphism, which is the value that proposition has to
be computed from, is itself available:
`DCAG.ProjGlobalSectionsAppTop.toBasicOpenOfGlobalSections_appTop` together with
`projAwayHom_apply_mk` evaluates it at `sⱼ/sᵢ`.

**No Stacks tag attribute is attached, and none is owed.** Tag 01NE is a representability
statement and nothing below is one of its assertions; Tag 01MN is the definition of the twisting
sheaf, and the trivialization of `𝒪(n)` on a standard open already carries Tag 01MS at
`DCAG.AlgebraicGeometry.ProjTrivialization.twistingSheafOverBasicOpenIsoUnit` and Tag 01MU at
`DCAG.AlgebraicGeometry.ModuleTwistIso.moduleTwistMap_isIso_on_whereInvertible`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AmpleProjectiveImmersion DCAG.ProjectiveFromSections
open DCAG.SectionsToProjectiveSpace

universe u w

namespace DCAG.TwistPullbackChart

/-! ### The twist on the standard open of a degree-one element -/

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Factoring a pinned morphism through the standard chart -/

section Factor

variable {X : Scheme.{u}} {n : ℕ}

/-- **A spanning family one of whose members is `1` has its morphism to `ℙⁿ_ℤ` landing inside the
matching standard chart.** The preimage of `D₊(Tᵢ)` is the nonvanishing locus of `tᵢ`
(`DCAG.SectionsToProjectiveSpace.preimage_basicOpen`), which is everything when `tᵢ = 1`. -/
theorem range_subset_chart {W : Scheme.{u}} (t : Fin (n + 1) → Γ(W, ⊤))
    (ht : Ideal.span (Set.range t) = ⊤) (i : Fin (n + 1)) (hti : t i = 1) :
    Set.range (toProjectiveSpaceAtUniverse t ht).base ⊆
      Set.range (AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n)
        (MvPolynomial.X i)).ι.base := by
  have hpre := preimage_basicOpen t ht i
  rw [hti, Scheme.basicOpen_one] at hpre
  rintro - ⟨x, rfl⟩
  have hx : (toProjectiveSpaceAtUniverse t ht).base x ∈
      AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) := by
    have hmem : x ∈ toProjectiveSpaceAtUniverse t ht ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) := by
      rw [hpre]; trivial
    exact hmem
  exact (Scheme.Opens.range_ι (U := AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n)
    (MvPolynomial.X i))).ge hx

/-- The pinned restriction of `g` to a chart lands inside the standard chart `D₊(Tᵢ)`. -/
theorem range_comp_subset_chart (g : X ⟶ projectiveSpaceAtUniverse.{u} n) (V : X.Opens)
    (t : Fin (n + 1) → Γ(V.toScheme, ⊤)) (ht : Ideal.span (Set.range t) = ⊤)
    (i : Fin (n + 1)) (hti : t i = 1)
    (hpin : V.ι ≫ g = toProjectiveSpaceAtUniverse t ht) :
    Set.range (V.ι ≫ g) ⊆
      Set.range (AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n)
        (MvPolynomial.X i)).ι := by
  rw [hpin]
  exact range_subset_chart t ht i hti

end Factor

end DCAG.TwistPullbackChart

end
