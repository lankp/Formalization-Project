/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Transform.StandardChart

/-!
# The blowup of a reduced scheme

The blowup of a reduced scheme is reduced, since it is covered by the spectra of affine blowup
algebras, which are subrings of localizations.

## Main results

* `AlgebraicGeometry.isReduced_blowUpAffineChartRing`
* `AlgebraicGeometry.isReduced_blowUp`

## References

* [Stacks Project, Tag 0808](https://stacks.math.columbia.edu/tag/0808)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The affine blowup algebra of a reduced ring is reduced. -/
theorem isReduced_blowUpAffineChartRing (U : X.affineOpens) (a : I.ideal U)
    [_root_.IsReduced (X.presheaf.obj (.op U.1))] :
    _root_.IsReduced (blowUpAffineChartRing I U a) := by
  have : _root_.IsReduced (Localization.Away (a : X.presheaf.obj (.op U.1))) := inferInstance
  rw [isReduced_iff_forall_pow_eq_zero]
  intro z n hn hzn
  exact Subtype.ext ((isReduced_iff_forall_pow_eq_zero.mp inferInstance) z.1 n hn
    (congrArg Subtype.val hzn))

/-- The blowup of a reduced scheme is reduced. -/
@[stacks 0808, instance]
theorem isReduced_blowUp [IsReduced X] : IsReduced (blowUp I) := by
  rw [IsReduced.iff_of_openCover _ (blowUpAffineChartCover I)]
  intro j
  have hU : _root_.IsReduced (X.presheaf.obj (.op j.1.1)) :=
    (affine_isReduced_iff (.of (X.presheaf.obj (.op j.1.1)))).mp
      (isReduced_of_isOpenImmersion j.1.2.isoSpec.inv)
  exact (affine_isReduced_iff (.of (blowUpAffineChartRing I j.1 j.2))).mpr
    (isReduced_blowUpAffineChartRing I j.1 j.2)

end AlgebraicGeometry

end
