/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartImmersionAssembly/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AmpleChartsOverBase.Basic
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteMorphismProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.ProjectivityLabelChoice.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCharts

/-!
# Step 4 of Stacks Tag 01VS: the chart assembly on the source side

Step 4 of the proof of [Stacks, Tag 01VS] reads: *comparing coordinates, `j⁻¹(D₊(Tᵢ)) = X_{aᵢ}`
and `j` is a closed immersion into an affine open on each chart, hence an immersion.* This file
performs the passage from chart-local immersions to `AlgebraicGeometry.IsImmersion`, which is the
last of the conditions that `DCAG.AmpleImmersionReduction.ChartImmersion` requires, and supplies
the one-chart case at the hypothesis step 2 actually produces — *algebra* generators rather than
module generators.

## What is assembled, and out of what

Three results of the library:

* `DCAG.ProjectivityLabelChoice.isImmersion_of_isImmersion_restrict`: a morphism is an
  immersion as soon as it is one over a family of opens covering only its **range**. This is
  `AlgebraicGeometry.IsZariskiLocalAtTarget.of_range_subset_iSup`.
* `DCAG.AlgebraicGeometry.ProjBaseChange.isIso_projCompare`: `Proj R[T₀, …, Tₙ] ≅ ℙⁿ_R`, the
  chart identification.
* `DCAG.FiniteMorphismProjective.chartImmersion` with
  `DCAG.FiniteMorphismProjective.awayEval`: the morphism
  `Spec A ⟶ Proj R[T₀, …, Tₙ]` through the standard chart, and the ring homomorphism it is `Spec`
  of.

## The objection that the glue is "target-local only", and why it fails

`DCAG.ProjectivityLabelChoice.isImmersion_of_isImmersion_restrict` takes a family of opens of the
*target*, so it looks unusable for a cover of `X` by the charts `X_{sᵢ}`. It is usable, and
`DCAG.ChartImmersionAssembly.isImmersion_of_isImmersion_restrict_of_cover` is the statement that
says so: a family of opens of the **source** covering `X`, each landing inside a member of a
family of opens of the target, *is* a family of opens of the target covering the range, because
the range of `p` is the image of `X = ⨆ i, U i`. The hypothesis
`Set.range p ⊆ ⨆ i, W i` is implied, and nothing more about the target family is needed — in
particular the `W i` are not required to cover the target, which is exactly the case for the
standard charts of `ℙⁿ_S` cut down over affine opens of `S`.

Two separate facts make the passage work, and only the second is specific to the chart route:

* the standard charts of `ℙⁿ_S` cover `ℙⁿ_S` outright over **any** base — the integral charts
  cover the integral model and `ℙⁿ_S` maps to it, so
  `DCAG.ChartImmersionAssembly.iSup_standardOpen_eq_top` needs no base hypothesis and the glue
  could be run through `AlgebraicGeometry.IsZariskiLocalAtTarget.of_iSup_eq_top` alone;
* the **refined** family, the `i`-th chart cut down over the affine open `Vᵢ` of `S` that
  `X_{sᵢ}` maps into, does *not* cover `ℙⁿ_S`, and that is where the range form is needed.
  `DCAG.ChartImmersionAssembly.isImmersion_of_isImmersion_chartOverRestrict` is the assembly at
  that family.

## Two docstrings in this tree assert a gap that is closed

The module docstrings of `SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison` and
`SchemeTheory.MorphismsOfSchemes.ProjectivityLabelChoice.Basic` both say that invertibility of
`DCAG.AlgebraicGeometry.ProjPolyChart.projCompare` is unproved, the second giving that as the
reason the chart route is blocked. It is proved:
`DCAG.AlgebraicGeometry.ProjBaseChange.isIso_projCompare` is a public instance, and
`DCAG.ChartImmersionAssembly.isImmersion_chartImmersion_projCompare` below consumes it.

## Main definitions

* `DCAG.ChartImmersionAssembly.chartOpenOver`: the `i`-th standard chart of `ℙⁿ_S`
  (`standardOpen`) cut down over an open of `S`.

## Main results

* `DCAG.ChartImmersionAssembly.iSup_standardOpen_eq_top`: **the standard charts cover `ℙⁿ_S`**.
* `DCAG.ChartImmersionAssembly.nvCover_le_preimage_chartOpen`: **`X_{sᵢ}` lies in the preimage of
  the `i`-th chart**, for the pinned morphism of a family of sections. This is the half of step 4's
  `j⁻¹(D₊(Tᵢ)) = X_{aᵢ}` that the assembly uses, and it holds because `sᵢ/sᵢ = 1`.

## What is not done

**No Stacks attribute is claimed, and in particular not tag 01VS.** Nothing here proves
`DCAG.AmpleImmersionReduction.ChartImmersion`: what the assembly still consumes is the
chart-local immersion hypothesis `∀ i, IsImmersion (p ∣_ chartOpenOver n S i (V i))`, and
producing it is [Stacks, Tag 01PW] together with the equalisation of the degrees of the numerators
it returns against the degree of the covering family. In particular no statement below mentions
ampleness, a tensor power or a degree.

The chart-local hypothesis is not yet connected to the one-chart case of the last section: that
connection needs the restriction `p ∣_ chartOpenOver n S i (V i)` identified with `Spec` of the
ring map `𝒪_S(Vᵢ)[T/Tᵢ] → 𝒪_X(X_{sᵢ})`, for which the handle is
`DCAG.SectionsToProjectiveSpace.resLE_toProjectiveSpaceAtUniverse` — the restriction of the
pinned morphism to the `i`-th chart is Mathlib's
`AlgebraicGeometry.Proj.toBasicOpenOfGlobalSections`, built directly from a ring homomorphism.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 0B3I](https://stacks.math.columbia.edu/tag/0B3I)
* [Stacks Project, Tag 01T2](https://stacks.math.columbia.edu/tag/01T2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.ProjectiveFromSections
open DCAG.SectionsToProjectiveSpace

namespace DCAG.ChartImmersionAssembly

open _root_.AlgebraicGeometry.ProjectiveSpace (standardOpen)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The standard charts of `ℙⁿ_S` over an arbitrary base -/

variable (n : ℕ) (S : Scheme.{u})

/-- **The `i`-th standard chart of `ℙⁿ_S` cut down over an open `V` of `S`.** This is the family
step 4 of [Stacks, Tag 01VS] uses, and unlike
`standardOpen` it does **not** cover `ℙⁿ_S`. -/
def chartOpenOver (i : Fin (n + 1)) (V : S.Opens) : (projectiveSpaceOver n S).Opens :=
  standardOpen n S i ⊓
    pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)) ⁻¹ᵁ V

/-! ### The charts of the source are the preimages of the charts of `ℙⁿ_S` -/

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L]

/-- **The chart `X_{sᵢ}` lies in the preimage of the `i`-th standard chart of `ℙⁿ_S`**, for a
morphism `p` pinned on that chart by the ratio family of a family `s` of global sections of an
invertible `L`.

This is the inclusion half of step 4's `j⁻¹(D₊(Tᵢ)) = X_{aᵢ}`, and it is the half the assembly
needs. It holds for the cheapest possible reason: on `X_{sᵢ}` the `i`-th ratio is
`sᵢ/sᵢ = 1` (`DCAG.ProjectiveFromSections.chartRatio_self`), whose nonvanishing open is
everything. -/
theorem nvCover_le_preimage_chartOpen {n : ℕ} (s : Fin (n + 1) → Γ(L, ⊤)) {S : Scheme.{u}}
    (p : X ⟶ projectiveSpaceOver n S) (i : Fin (n + 1))
    (hchart : (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i)) :
    nvCover s i ≤ p ⁻¹ᵁ standardOpen n S i := by
  have h2 : toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i) ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) = ⊤ := by
    rw [preimage_basicOpen, chartRatio_self, Scheme.basicOpen_one]
  have key : (nvCover s i).ι ⁻¹ᵁ (p ⁻¹ᵁ standardOpen n S i) = ⊤ :=
    (congrArg (fun q : (nvCover s i).toScheme ⟶ projectiveSpaceAtUniverse.{u} n =>
      q ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n)
        (MvPolynomial.X i)) hchart).trans h2
  intro x hx
  have hr : x ∈ Set.range (nvCover s i).ι.base := by
    rw [Scheme.Opens.range_ι]; exact hx
  obtain ⟨y, hy⟩ := hr
  have hy' : y ∈ (nvCover s i).ι ⁻¹ᵁ (p ⁻¹ᵁ standardOpen n S i) := key ▸ trivial
  rw [← hy]
  exact hy'

end DCAG.ChartImmersionAssembly

end
