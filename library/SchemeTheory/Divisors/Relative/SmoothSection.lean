/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Relative/SmoothSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Divisors.SyntomicIntoSmooth

/-!
# Sections of a smooth morphism

## Main results

* `DCAG.AlgebraicGeometry.isImmersion_of_comp_eq_id`: a section of a morphism of schemes is an
  immersion.
* `DCAG.AlgebraicGeometry.isRegularImmersion_of_smooth_section`: a section of a smooth morphism is
  a regular immersion.

## References

* [Stacks Project, Lemma 31.22.5 (Tag 067R)](https://stacks.math.columbia.edu/tag/067R)
* [Stacks Project, Lemma 31.22.7 (Tag 067U)](https://stacks.math.columbia.edu/tag/067U)
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- A morphism of schemes which admits a retraction is an immersion: its composite with the
retraction is the identity, which is an immersion, and an immersion factors through any
morphism whose composite with it is an immersion. -/
theorem isImmersion_of_comp_eq_id (σ : S ⟶ X) (f : X ⟶ S) (hσ : σ ≫ f = 𝟙 S) :
    IsImmersion σ := by
  have : IsImmersion (σ ≫ f) := by rw [hσ]; infer_instance
  exact IsImmersion.of_comp σ f

/-- A section `σ` of a smooth morphism `f : X ⟶ S` of schemes is a regular immersion. -/
@[stacks 067R,
  sga "6 VII 1.10" "section case",
  ega "IV 17.12.3" "necessity",
  sga "6 VII 4.2" "more general",
  sga "6 VIII 1.3" "more general",
  sga "6 VIII 2.4" "special case",
  stacks 0FF1 "first assertion: a section s of a smooth morphism p is a regular immersion; it is
Stacks 067R"]
theorem isRegularImmersion_of_smooth_section (f : X ⟶ S) [Smooth f] (σ : S ⟶ X)
    (hσ : σ ≫ f = 𝟙 S) :
    letI : IsImmersion σ := isImmersion_of_comp_eq_id σ f hσ
    IsRegularImmersion σ := by
  have : IsImmersion σ := isImmersion_of_comp_eq_id σ f hσ
  have : Smooth (σ ≫ f) := by rw [hσ]; infer_instance
  exact isRegularImmersion_of_smooth_of_smooth σ f

end DCAG.AlgebraicGeometry

end
