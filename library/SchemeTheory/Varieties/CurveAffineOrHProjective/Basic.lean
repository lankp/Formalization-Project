/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveAffineOrHProjective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.HProjectiveProper.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericBaseChange
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.LimitsOfSchemes.AffineBaseCohomology
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Varieties.Curve.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A curve is affine or H-projective, from a compactification and the inner claim

[Stacks, Tag 0A27] says that a curve over a field is either an affine scheme or H-projective
over that field. Its proof chooses a compactification `j : X ⟶ X̄` with `X̄` an H-projective
curve whose complement consists of finitely many closed points ([Stacks, Tag 0BXW]); if the
complement is empty then `X ≅ X̄` is H-projective, and otherwise it is enough, by
[Stacks, Tag 09N9], that `X̄ ∖ {x₁}` is affine for one point `x₁` of the complement — which is
the *inner claim* of the tag, proved there by a cohomological argument.

This file assembles the tag from those two inputs, neither of which is available in this
repository: the compactification and the inner claim are hypotheses of
`AlgebraicGeometry.isAffine_or_exists_isClosedImmersion_of_compactification`, and no
`@[stacks]` attribute is attached to anything here. What *is* proved unconditionally is the step
the source performs with [Stacks, Tag 09N9]: a quasi-compact open of a locally Noetherian scheme
of dimension at most one which is contained in an affine open is itself affine, hence a
quasi-compact open subscheme of such a scheme with that property is an affine scheme.

## Main results

* `AlgebraicGeometry.krullDimLE_one_stalk_of_topologicalKrullDim_le_one`: the local rings of a
  scheme of dimension at most one have Krull dimension at most one.

## Implementation notes

**H-projectivity is spelled out as the existential**, exactly as in
`DCAG.AlgebraicGeometry.F3b.HProjectiveProper.Basic` and
`DCAG.AlgebraicGeometry.F3b.HProjectiveProper.Transfer`: there is no named predicate for
"admits a closed immersion into relative projective space over the base" in this repository, so
both the hypothesis on `X̄` and the conclusion on `X` are written
`∃ n i, IsClosedImmersion i ∧ i ≫ (ℙⁿ_S ↘ S) = f`. The `r = 0` branch is then literally
`AlgebraicGeometry.exists_isClosedImmersion_projectiveSpaceOver_of_iso`, with no bridging lemma.

**The inner claim is taken in the form "the complement of a point of the complement is an affine
open".** Writing it as `∃ U : X̄.Opens, (U : Set X̄) = {x}ᶜ ∧ IsAffineOpen U` folds in the
closedness of `{x}` — part (3) of [Stacks, Tag 0BXW] — rather than carrying it as a separate
hypothesis, and is what
`DCAG.ProjectiveSpaceSections.isAffineOpen_compl_singleton_of_isClosedImmersion` produces once
its generating pair is available.

**Only quasi-compactness of `X` is used, not the full curve hypothesis on it.** The binder
`[IsCurve k f]` is kept because it is the hypothesis of [Stacks, Tag 0A27]; the curve hypothesis
on `X̄` is used in earnest, for local Noetherianness and for the dimension bound. That `X̄` is
again a curve is not part of the conclusion of [Stacks, Tag 0BXW] but is established in its
proof, so it appears here as a hypothesis.

## References

* [Stacks Project, Tag 0A27](https://stacks.math.columbia.edu/tag/0A27)
* [Stacks Project, Tag 0BXW](https://stacks.math.columbia.edu/tag/0BXW)
* [Stacks Project, Tag 09N9](https://stacks.math.columbia.edu/tag/09N9)
* [Stacks Project, Tag 04MU](https://stacks.math.columbia.edu/tag/04MU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **The local rings of a scheme of dimension at most one have Krull dimension at most one.**
The dimension of a scheme is the supremum of the Krull dimensions of its local rings
([Stacks, Tag 04MU], `AlgebraicGeometry.topologicalKrullDim_eq_iSup_krullDimOfRing_stalk`), so
each of them is bounded by it. -/
public theorem krullDimLE_one_stalk_of_topologicalKrullDim_le_one (X : Scheme.{u})
    (hX : topologicalKrullDim X ≤ 1) (x : X) : Ring.KrullDimLE 1 (X.presheaf.stalk x) :=
  Ring.krullDimLE_iff.mpr <| le_trans
    (le_iSup (fun y : X => ringKrullDim (X.presheaf.stalk y)) x)
    (by rw [← topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]; exact hX)

end AlgebraicGeometry

end
