/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/SuccessiveCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.CompositeCentre
public import SchemeTheory.Divisors.SecondCentreExistence

/-!
# Two successive blowups are one

Let `Y` be a quasi-compact and quasi-separated scheme, `b` the blowup of `Y` in a center `I` of
finite presentation, and `Z'` such a center on the blowup. The composite of the two blowups is the
blowup of `Y` in a center of finite presentation with support `Supp I ∪ b (Supp Z')`.

## Main results

* `DCAG.Blowup.exists_centre_of_successive`

## References

* [Stacks Project, Tag 080B](https://stacks.math.columbia.edu/tag/080B)
* [Stacks Project, Tag 0803](https://stacks.math.columbia.edu/tag/0803)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Blowup

/-- Let `Y` be quasi-compact and quasi-separated, `I` a center on `Y` of finite presentation with
support outside `U`, and `Z'` a center of finite presentation on the blowup `b` with support outside
`b⁻¹ U`. The composite of the two blowups is the blowup of `Y` in a center of finite presentation
with support `Supp I ∪ b (Supp Z')`, which lies outside `U`. -/
theorem exists_centre_of_successive {Y : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] (U : Y.Opens)
    (I : Y.IdealSheafData) (hI : FinitePresentation I.subschemeι)
    (hUI : Disjoint (U : Set Y) (I.support : Set Y))
    (Z' : (AlgebraicGeometry.blowUp I).IdealSheafData)
    (hZ' : FinitePresentation Z'.subschemeι)
    (hUZ' : Disjoint ((AlgebraicGeometry.blowUpToBase I ⁻¹ᵁ U :
        (AlgebraicGeometry.blowUp I).Opens) : Set (AlgebraicGeometry.blowUp I))
      (Z'.support : Set (AlgebraicGeometry.blowUp I))) :
    ∃ K : Y.IdealSheafData, FinitePresentation K.subschemeι ∧
      Disjoint (U : Set Y) (K.support : Set Y) ∧
      K.supportSet = I.supportSet ∪
          (AlgebraicGeometry.blowUpToBase I).base '' Z'.supportSet ∧
        Nonempty (Over.mk (AlgebraicGeometry.blowUpToBase Z' ≫
          AlgebraicGeometry.blowUpToBase I) ≅ Over.mk (AlgebraicGeometry.blowUpToBase K)) := by
  obtain ⟨d, J, -, hJft, -, hcomap⟩ := exists_secondCentre I
    ((DCAG.Flatness.finitePresentation_subschemeι_iff I).mp hI) Z'
    ((DCAG.Flatness.finitePresentation_subschemeι_iff Z').mp hZ')
  have hsupp : (I * J).supportSet =
      I.supportSet ∪ (AlgebraicGeometry.blowUpToBase I).base '' Z'.supportSet :=
    AlgebraicGeometry.supportSet_mul_eq_union_image I Z' d J hcomap
  refine ⟨I * J, AlgebraicGeometry.finitePresentation_mul_subschemeι I J hI hJft, ?_, hsupp,
    AlgebraicGeometry.nonempty_blowUpCompositionIso I Z' d J hcomap⟩
  change Disjoint (U : Set Y) ((I * J).supportSet)
  rw [hsupp, Set.disjoint_union_right]
  refine ⟨hUI, Set.disjoint_left.mpr ?_⟩
  rintro x hxU ⟨y, hy, rfl⟩
  exact Set.disjoint_left.mp hUZ' hxU hy

end DCAG.Blowup

end
