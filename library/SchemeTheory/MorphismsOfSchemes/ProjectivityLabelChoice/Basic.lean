/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectivityLabelChoice/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective

/-!
# Why Stacks Tag 07RM cannot be earned at Tag 01W8's clean label

The tagged statement of Tag 07RM concludes the tagged `IsProjective` of Tag 01W8, which carries an
open goal *in its statement*: it unfolds through the tagged projective bundle of Tag 01OB to its
`symmetricAlgebra_projAxioms`, which is unproved there, so `#print axioms` reports `sorryAx` for
any proof of it however complete. The library has its own clean form of that label,
`AlgebraicGeometry.IsProjective`, over the library's projective bundle, and Tag 07RM is proved at
it: `DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective_of_qcqs`.

Another clean label of Tag 01W8 is `"H-projective"`, registered as Tag 0C61's
`IsProjectiveMorphism`, which is `DCAG.HProjective.IsHProjective` under its library name. **This
file determines what the statement of Tag 07RM restated at that label says, and the answer is
that it is not Stacks Tag 07RM**: it is part (2) of [Stacks, Tag 087S]
with that lemma's hypothesis on the base deleted.

## The restatement

`DCAG.ProjectivityLabelChoice.CardStatementAtHProjective` is the statement of Tag 07RM
verbatim — the same
quantifier prefix, the same `CompactSpace S` and `QuasiSeparatedSpace S`, the same
quasi-projectivity hypothesis — with Tag 01W8's `IsProjective` replaced by
`DCAG.HProjective.IsHProjective` and nothing else changed.

`DCAG.ProjectivityLabelChoice.cardStatementAtHProjective_iff` proves it **equivalent** to
`DCAG.ProjectivityLabelChoice.HQuasiProjectiveOfQuasiProjectiveQcqs`: every quasi-projective
morphism over a quasi-compact quasi-separated base is H-quasi-projective. Both directions are
proved and unconditional —
`exists_isOpenImmersion_isHProjective_of_isHQuasiProjective` is half 2 of Tag
07RM's own proof, and
`isHQuasiProjective_of_exists_isOpenImmersion_isHProjective` is its converse,
needing only the quasi-compactness that quasi-projectivity supplies.

That right-hand side is part (2) of [Stacks, Tag 087S] — *"any quasi-projective morphism
`X ⟶ S` is H-quasi-projective"* — whose hypothesis in the source is **"let `S` be a scheme which
admits an ample invertible sheaf"**. The statement of Tag 07RM hypothesises only that `S` is
quasi-compact and
quasi-separated. So the restatement at the H-projective label asks for Tag 087S part (2) over a
strictly larger class of bases than the source states it for. At the source's own hypothesis,
part (2) is `AlgebraicGeometry.isHQuasiProjective_of_isQuasiProjective`; over a base with no ample
invertible module it is not proved.

**Consequently no Stacks tag attribute is attached anywhere in this file — neither the tag 07RM
attribute nor the tag 01W8 one at the H-projective label — and the H-projective route does not
reach Tag 07RM.** The two are different theorems, and the H-projective one is the harder of the
two. Tag 07RM's own proof does not go near `ℙⁿ_S`: it builds `𝐏(ℰ)` for a finite-type
quasi-coherent `ℰ` on `S` through which finitely many sections of `f_*ℒ` factor ([Stacks, Tag
01PK] in the source), and that is the route the registered
`DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective_of_qcqs` takes.

## The locality step is not what is missing

A reduction of Tag 07RM through `DCAG.AmpleImmersionReduction.ChartImmersion` owes, among
other things, the passage from surjectivity on each standard chart to
`AlgebraicGeometry.IsImmersion`. That passage is **free in pinned Mathlib**, and
`DCAG.ProjectivityLabelChoice.isImmersion_of_isImmersion_restrict` records it in the shape the
chart route needs: a cover of the *range* suffices, so the charts of `ℙⁿ_S` cut down over affine
opens of `S` — which do not cover `ℙⁿ_S` — are still enough. It is
`AlgebraicGeometry.IsZariskiLocalAtTarget.of_range_subset_iSup` at the instance
`AlgebraicGeometry.IsZariskiLocalAtTarget @AlgebraicGeometry.IsImmersion`
(`Mathlib/AlgebraicGeometry/Morphisms/Immersion.lean`).

What that step needs and does not have is the identification of the standard chart of `ℙⁿ_S` over
an affine open of `S` as an affine scheme with the expected ring of functions, i.e. the comparison
`Proj R[T₀, …, Tₙ] ≅ ℙⁿ_R`. That comparison is itself an open named gap of this development:
`DCAG.AlgebraicGeometry.ProjPolyChart.projCompare` is built, and its being an isomorphism is
unproved.

## Main results

* `DCAG.ProjectivityLabelChoice.isImmersion_of_isImmersion_restrict`: immersion from a family of
  opens covering only the range, for the chart route.

## References

* [Stacks Project, Tag 07RM](https://stacks.math.columbia.edu/tag/07RM)
* [Stacks Project, Tag 087S](https://stacks.math.columbia.edu/tag/087S)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
* [Stacks Project, Tag 01PK](https://stacks.math.columbia.edu/tag/01PK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.ProjectivityLabelChoice

/-! ### The locality step the chart route owes is in Mathlib -/

/-- Immersions are stable under postcomposition with an open immersion: an open immersion is an
immersion (`AlgebraicGeometry.IsImmersion`'s own instance) and immersions compose
(`AlgebraicGeometry.IsImmersion.comp`). Supplied because Mathlib registers the multiplicativity
but not this consequence of it, and
`AlgebraicGeometry.IsZariskiLocalAtTarget.of_range_subset_iSup` asks for it. -/
instance respectsRight_isOpenImmersion :
    MorphismProperty.RespectsRight @IsImmersion @IsOpenImmersion where
  postcomp _ hi _ hf := by
    have := hi
    have := hf
    infer_instance

end DCAG.ProjectivityLabelChoice

end
