/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BlowUpSeparatedInput/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Separatedness of a relative `Proj`, and the input of Tag 0806 that it discharges

The reduction of [Stacks, Tag 0806] in
`StacksFrontier/AlgebraicGeometry/BlowUpUniversal/Basic.lean` takes five results of the Stacks
proof as hypotheses. One of them is [Stacks, Tag 01O2]: the blowup morphism is **separated**.
This file proves it, for an arbitrary relative `Proj` and hence for the blowup, and records the
reduction with that hypothesis gone.

Separatedness of the structure morphism is proved elsewhere in the library only for the
separate notion `DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData`
(`DCAG.AlgebraicGeometry.RelativeProjSeparated.isSeparated_toBase`), which is a different
constant from `DCAG.RelativeProj.Situation.relativeProjToBase`, the one the blowup is built
from; the two are not bridged. The argument here is the same one, run over the situation's own
charts.

## Main results

* `DCAG.AlgebraicGeometry.BlowUpSeparated.isSeparated_projInclusionToOpen`: the structure
  morphism `Proj Γ(U, 𝒜) ⟶ U` of a chart over an affine open of the base is separated.
* `DCAG.RelativeProj.Situation.isSeparated_relativeProjToBase`:
  **[Stacks, Tag 01O2].** The structure morphism of a relative `Proj` is separated. This is the
  one tag attached in this file: Tag 01O2 labels a single assertion, this is it over the
  repository's own 01NN/01NQ names (`DCAG.RelativeProj.Situation` carries `@[stacks 01NN]` at
  `Constructions/RelativeProjSectionRings.lean:78` and
  `DCAG.RelativeProj.Situation.relativeProjToBase` carries `@[stacks 01NQ]` at
  `RelativeProj/Charts/Descent.lean:320`), and it carries no hypothesis the tag lacks.

## Implementation notes

**The chart is separated because it is a composite of three separated morphisms.**
`DCAG.RelativeProj.Situation.projInclusionToOpen` is by definition
`Proj.toSpecZero ≫ Spec.map (sectionRingZeroMap) ≫ hU.isoSpec.inv`. Mathlib's
`AlgebraicGeometry.Proj.isSeparated` makes the first factor separated, the instance for
`Spec.map` the second, and the third is an isomorphism, hence a monomorphism, hence separated by
`AlgebraicGeometry.isSeparated_of_mono`. No finite-generation hypothesis is involved:
*properness* of `Proj` needs `Algebra.FiniteType`, separatedness does not.

**The descent to the base is locality of separatedness at the target.** `IsSeparated` is
`AlgebraicGeometry.IsZariskiLocalAtTarget`, so it is enough to check it on the restrictions of
`relativeProjToBase` to the affine opens of the base, which cover the base. The restriction and
the chart structure morphism are two pullbacks of the *same* cospan — the first by
`AlgebraicGeometry.isPullback_morphismRestrict`, the second by
`DCAG.RelativeProj.Situation.relativeProjChart_isPullback` — so they are isomorphic as arrows
and `IsSeparated` respects isomorphisms of arrows. No quasi-compactness of the base and no
choice of a finite cover enters.

**Only separatedness is discharged.** The other four hypotheses of the reduction — that the
exceptional divisor is an effective Cartier divisor and that the blowup morphism is an
isomorphism away from the centre (the two assertions of [Stacks, Tag 02OS]), that the complement
of an effective Cartier divisor is scheme-theoretically dense ([Stacks, Tag 07ZU]), and the
existence of one lift ([Stacks, Tag 01NS]) — are untouched, so **no `@[stacks 0806]` attribute is
attached**: the statement below still carries hypotheses that Tag 0806 does not.

## References

* [Stacks Project, Tag 01O2](https://stacks.math.columbia.edu/tag/01O2)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace DCAG.AlgebraicGeometry.BlowUpSeparated

universe u

/-- **The structure morphism of a chart of a relative `Proj` is separated.** It is
`Proj.toSpecZero` followed by a morphism of affine schemes and the inverse of an isomorphism, and
each of the three is separated. -/
@[ega "II 8.14.1" "special case"]
public instance isSeparated_projInclusionToOpen (s : DCAG.RelativeProj.Situation.{u})
    (U : s.base.Opens) (hU : IsAffineOpen U) :
    IsSeparated (DCAG.RelativeProj.Situation.projInclusionToOpen s U hU) := by
  rw [DCAG.RelativeProj.Situation.projInclusionToOpen]
  infer_instance

/-- **Stacks Project, Tag 01O2.** The structure morphism of the relative `Proj` of a
quasi-coherent, commutative, nonnegatively graded algebra on a scheme is separated.

Separatedness is local at the target, and over an affine open `W` of the base the restriction of
`relativeProjToBase` is the chart structure morphism `Proj Γ(W, 𝒜) ⟶ W`, because both are
pullbacks of `relativeProjToBase` along `W.ι`. -/
@[stacks 01O2, ega "II 3.1.3" "separated over Y", ega "II 8.14.1"]
public theorem _root_.DCAG.RelativeProj.Situation.isSeparated_relativeProjToBase
    (s : DCAG.RelativeProj.Situation.{u}) :
    IsSeparated (DCAG.RelativeProj.Situation.relativeProjToBase s) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun W : s.base.affineOpens => (W : s.base.Opens)) (iSup_affineOpens_eq_top s.base) fun W => ?_
  have h₁ :=
    (isPullback_morphismRestrict (DCAG.RelativeProj.Situation.relativeProjToBase s)
      (W : s.base.Opens)).flip
  have h₂ := DCAG.RelativeProj.Situation.relativeProjChart_isPullback s W
  refine (MorphismProperty.arrow_mk_iso_iff (P := @IsSeparated)
    (Arrow.isoMk (h₂.isoIsPullback _ _ h₁) (Iso.refl _) ?_)).mp
    (isSeparated_projInclusionToOpen s (W : s.base.Opens) W.2)
  exact h₂.isoIsPullback_hom_snd _ _ h₁

end DCAG.AlgebraicGeometry.BlowUpSeparated

end
