/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.TwistTransport
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison

/-!
# The twist transport of a coefficient extension, reduced to the standard charts

The twist transport for a change of coefficient ring of a polynomial algebra is carried, in this
library, by the hypothesis `DCAG.ProjectiveCohomology.HasPolyTwistTransport`: that the inverse
image along `DCAG.ProjectiveCohomology.projModelMap` of the twisting sheaf of `ℤ[T₀, …, Tₙ]` is
isomorphic to the twisting sheaf of `S[T₀, …, Tₙ]`, in every degree. Six tags hang off it. This
file reduces it to a chart-local statement.

That hypothesis is weaker than Tag 01N2's twist assertion, which is about the canonical
comparison for an arbitrary graded algebra and an arbitrary base change, and nothing here or
downstream of it carries that tag.

Two steps, both of them changes of form rather than mathematics.

First, `projModelMap n f` is by definition `AlgebraicGeometry.Proj.map` of the graded map
`DCAG.ProjectiveCohomology.polyGradedMap`, and `DCAG.ProjTwistComparison.twistMap` is a
morphism of exactly the shape the hypothesis asks for an isomorphism of — its target is the
twisting sheaf itself, not an inverse image of it along the inclusion of a domain of definition.
So the hypothesis follows from invertibility of that comparison map, with nothing to transport.

Second, invertibility of a morphism of sheaves of modules is local on the base, and for a graded
map whose domain of definition is everything the standard opens `D₊(ψ f)` with `f` homogeneous of
positive degree cover the base. So invertibility of the comparison map follows from invertibility
of each of its restrictions to such an open.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport_of_isIso_twistMap`:
  **the bridge to the carried hypothesis.** If the comparison map of
  `DCAG.ProjectiveCohomology.polyGradedMap` at `ULift ℤ → S` is invertible in every degree,
  then `DCAG.ProjectiveCohomology.HasPolyTwistTransport` holds.

## What this does not prove

The reduction below is **not** the one that discharges
`DCAG.ProjectiveCohomology.HasPolyTwistTransport`, and **no project tag attribute is attached
here.** The hypothesis of the reduction is strictly stronger than its conclusion.
`HasPolyTwistTransport` is proved in
`library/SchemeTheory/ConstructionsOfSchemes/TwistChartLocality/ChartGamma.lean`, by
`DCAG.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport`, along the chain the
implementation notes below describe.

The chart-local statement this file envisaged runs as follows. By
`DCAG.AlgebraicGeometry.TwistChartLocality.map_homEquiv_symm` the restriction of the
comparison map to a chart is again an inverse adjoint transpose, of a morphism built from
`DCAG.ProjTwistComparison.pushforwardTwistMap`, which has a formula on sections; by
`DCAG.AlgebraicGeometry.TwistChartLocality.isIso_transpose_of_isIso_extension` such a
transpose over an affine base is invertible as soon as the base change of its global sections
is; and the base change of the global sections in question is
`DCAG.ProjStandardOpenBaseChange.standardOpenBaseChange`, read in the chart-sections model
through `DCAG.AlgebraicGeometry.TwistAwayBridge.twistAwayEquiv`. The steps still missing
between those are listed in the implementation notes.

## Implementation notes

The reduction is stated for a hypothesis `DCAG.AlgebraicGeometry.ProjShared.mapDomain 𝒜 ℬ ψ =
⊤` rather than for `ℬ₊ ≤ 𝒜₊.map ψ`, which is what `AlgebraicGeometry.Proj.map` takes: the two
say the same thing, but only the first is in the form
`DCAG.AlgebraicGeometry.ProjShared.mem_mapDomain_iff` consumes, and that membership
characterisation is exactly the cover.

The reduction below is stated for the *restrictions* to the standard opens, and that is not the
form the chart algebra is available in. The chain that discharges it therefore does not pass
through this file: `library/SchemeTheory/ConstructionsOfSchemes/TwistChartLocality/AwayChart.lean`
changes the
form to the inverse images along the chart spectra `AlgebraicGeometry.Proj.awayι`, which are
morphisms out of literal affine spectra, and from there

* `library/SchemeTheory/ConstructionsOfSchemes/TwistChartLocality/ChartTranspose.lean` identifies
  the chart
  inverse image of the comparison map with an inverse adjoint transpose along `Spec.map` of the
  chart ring homomorphism, which removes both the conjugation this file used to record as owed
  and the transport along `AlgebraicGeometry.Scheme.isoSpec`, the chart being a spectrum on the
  nose rather than only up to isomorphism;
* `library/SchemeTheory/ConstructionsOfSchemes/TwistChartLocality/ChartQcoh.lean` discharges the
  quasi-coherence of the two inverse images;
* `library/SchemeTheory/ConstructionsOfSchemes/TwistChartLocality/ChartBaseChange.lean` discharges
  the
  invertibility of the coefficient extension of the chart comparison, for `f` of degree one.

* `library/SchemeTheory/ConstructionsOfSchemes/TwistChartLocality/ChartGamma.lean` identifies the
  global
  sections of that transpose with the algebraic map of degree-zero localizations
  `𝒜(n)₍f₎ → ℬ(n)₍ψ f₎`, and closes the chain.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousIdeal
open DCAG.AlgebraicGeometry.ProjShared

namespace DCAG.AlgebraicGeometry.TwistChartLocality

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### The bridge to the carried hypothesis -/

section Transport

open DCAG.ProjectiveCohomology

variable (S : Type u) [CommRing S] (n : ℕ)

/-- **The carried hypothesis of the twist transport follows from invertibility of the comparison
map.** `DCAG.ProjectiveCohomology.projModelMap` is `AlgebraicGeometry.Proj.map` of
`DCAG.ProjectiveCohomology.polyGradedMap`, and the target of
`DCAG.ProjTwistComparison.twistMap` is the twisting sheaf itself, so an invertible comparison
map is literally the isomorphism that
`DCAG.ProjectiveCohomology.HasPolyTwistTransport` asserts to exist. -/
public theorem hasPolyTwistTransport_of_isIso_twistMap
    (h : ∀ d : ℤ, IsIso (DCAG.ProjTwistComparison.twistMap
      (polyGradedMap (Fin (n + 1)) (fromULiftInt S))
      (irrelevant_le_map_polyGradedMap (Fin (n + 1)) (fromULiftInt S)) d)) :
    HasPolyTwistTransport S n := by
  refine fun d => ⟨@asIso _ _ _ _ _ (h d)⟩

end Transport

end DCAG.AlgebraicGeometry.TwistChartLocality

end
