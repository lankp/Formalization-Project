/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BlowUpSeparatedInput/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative `Proj` is separated

The structure morphism of the relative homogeneous spectrum of a quasi-coherent graded algebra is
separated.

## Main results

* `isSeparated_projInclusionToOpen`: the structure morphism `Proj Γ(U, 𝒜) ⟶ U` of a chart of a
  relative `Proj` is separated.
* `_root_.DCAG.RelativeProj.Situation.isSeparated_relativeProjToBase`: the structure morphism of the
  relative `Proj` of a quasi-coherent, commutative, nonnegatively graded algebra is separated.

## References

* [Stacks Project, Tag 01O2](https://stacks.math.columbia.edu/tag/01O2)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace DCAG.AlgebraicGeometry.BlowUpSeparated

universe u

/-- The structure morphism `Proj Γ(U, 𝒜) ⟶ U` of a chart of a relative `Proj` is separated. -/
@[ega "II 8.14.1" "special case"]
instance isSeparated_projInclusionToOpen (s : DCAG.RelativeProj.Situation.{u})
    (U : s.base.Opens) (hU : IsAffineOpen U) :
    IsSeparated (DCAG.RelativeProj.Situation.projInclusionToOpen s U hU) := by
  rw [DCAG.RelativeProj.Situation.projInclusionToOpen]
  infer_instance

/-- [Stacks, Tag 01O2] The structure morphism of the relative `Proj` of a quasi-coherent,
commutative, nonnegatively graded algebra is separated. -/
@[stacks 01O2, ega "II 3.1.3" "separated over Y", ega "II 8.14.1"]
theorem _root_.DCAG.RelativeProj.Situation.isSeparated_relativeProjToBase
    (s : DCAG.RelativeProj.Situation.{u}) :
    IsSeparated (DCAG.RelativeProj.Situation.relativeProjToBase s) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun W : s.base.affineOpens ↦ (W : s.base.Opens)) (iSup_affineOpens_eq_top s.base) fun W ↦ ?_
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
