/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSeparated/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled

import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative homogeneous spectrum is separated

Let `A` be a quasi-coherent commutative `𝒪_S`-algebra, graded in nonnegative degrees.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjSeparated.isSeparated_toBase`: the structure morphism of a
  relative homogeneous spectrum is separated.
* `DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section`: a section of a
  separated morphism of schemes is a closed immersion.

## References

* [Stacks Project, Tag 01MC](https://stacks.math.columbia.edu/tag/01MC)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01KT](https://stacks.math.columbia.edu/tag/01KT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.RelativeProjSeparated

universe u

section Chart

variable {S : Scheme.{u}} (𝒜 : DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra S)

/-- The structure morphism of a chart of a relative homogeneous spectrum is separated. -/
@[ega "II 8.14.1" "special case"]
instance isSeparated_toOpen (U : S.AffineZariskiSite) : IsSeparated (𝒜.toOpen U) := by
  rw [DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra.toOpen]
  infer_instance

end Chart

section Base

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- The structure morphism of the chart over an affine open of the base is separated. -/
@[ega "II 8.14.1" "special case"]
instance isSeparated_projInclusionToOpen (U : S.Opens) (hU : IsAffineOpen U) :
    IsSeparated (projInclusionToOpen A U hU) :=
  isSeparated_toOpen A.toGradedAlgebra ⟨U, hU⟩

/-- The structure morphism of a relative homogeneous spectrum is separated. -/
@[ega "II 3.1.3", ega "II 8.14.1"]
theorem isSeparated_toBase (P : RelativeProjData A) : IsSeparated P.toBase := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun V : S.affineOpens ↦ (V : S.Opens)) (iSup_affineOpens_eq_top S) fun V ↦ ?_
  have h₁ := (isPullback_morphismRestrict P.toBase (V : S.Opens)).flip
  have h₂ := P.chart_isPullback (V : S.Opens) V.2
  refine (MorphismProperty.arrow_mk_iso_iff (P := @IsSeparated)
    (Arrow.isoMk (h₂.isoIsPullback _ _ h₁) (Iso.refl _) ?_)).mp
    (isSeparated_projInclusionToOpen A (V : S.Opens) V.2)
  exact h₂.isoIsPullback_hom_snd _ _ h₁

end Base

/-- A section of a separated morphism of schemes is a closed immersion. -/
@[stacks 024T "part (2)",
  ega "I 5.4.4" "special case",
  ega "I 5.4.6",
  ega "IV 16.2.3" "special case",
  sga "3 II 4.11.4" "more general",
  sga "3 VIB 5.1" "more general",
  sga "3 VIB 5.6.3" "(i) ⇒ (ii)"]
theorem isClosedImmersion_of_section {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]
    (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) : IsClosedImmersion σ :=
  have : IsClosedImmersion (σ ≫ f) := hσ ▸ inferInstance
  IsClosedImmersion.of_comp σ f

end DCAG.AlgebraicGeometry.RelativeProjSeparated
