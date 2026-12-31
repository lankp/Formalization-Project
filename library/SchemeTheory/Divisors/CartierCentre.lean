/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/CartierCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ClassifyingMorphism

/-!
# The blowup in an effective Cartier divisor

The blowup of a scheme in an effective Cartier divisor is an isomorphism.

## Main results

* `DCAG.Blowup.isIso_blowUpToBase_of_isEffectiveCartierDivisor`

## References

* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
* [Stacks Project, Tag 0807](https://stacks.math.columbia.edu/tag/0807)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.Blowup

/-- The blowup of a scheme in an effective Cartier divisor is an isomorphism. -/
@[stacks 0807]
theorem isIso_blowUpToBase_of_isEffectiveCartierDivisor {X : Scheme.{u}}
    (I : X.IdealSheafData) (hI : DCAG.Divisors.IsEffectiveCartierDivisor I) :
    IsIso (AlgebraicGeometry.blowUpToBase I) := by
  classical
  obtain ⟨hB, ⟨hT⟩⟩ := isTerminal_blowUp I
  have hX : IsCartierOver I (Over.mk (𝟙 X)) := by
    change DCAG.Divisors.IsEffectiveCartierDivisor (I.comap (𝟙 X))
    simpa using hI
  let T : CartierOver I := ⟨Over.mk (AlgebraicGeometry.blowUpToBase I), hB⟩
  let Y : CartierOver I := ⟨Over.mk (𝟙 X), hX⟩
  let g : Y ⟶ T := hT.from Y
  let f : T ⟶ Y :=
    InducedCategory.homMk (Over.homMk (AlgebraicGeometry.blowUpToBase I) (by simp [T, Y]))
  exact ⟨⟨g.hom.left, congrArg (fun k : T ⟶ T ↦ k.hom.left) (hT.hom_ext (f ≫ g) (𝟙 T)),
    Over.w g.hom⟩⟩

end DCAG.Blowup

end
