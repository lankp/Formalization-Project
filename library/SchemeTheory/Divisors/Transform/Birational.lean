/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/Birational.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Divisors.Transform.Integral
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic

/-!
# The blowup of an integral scheme is birational

The blowup of an integral scheme in a nonzero quasi-coherent ideal is birational.

## Main results

* `AlgebraicGeometry.isBirational_blowUpToBase`

## References

* [Stacks Project, Tag 02ND](https://stacks.math.columbia.edu/tag/02ND)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 0BFM](https://stacks.math.columbia.edu/tag/0BFM)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The open complement of the center. -/
private abbrev centreCompl : X.Opens := ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩

/-- A point of the blowup over the generic point lies over the complement of the center. -/
private theorem mem_preimage_centreCompl [IsIntegral X] (hI : I ≠ ⊥) {y : blowUp I}
    (h : blowUpToBase I y = genericPoint X) : y ∈ blowUpToBase I ⁻¹ᵁ centreCompl I := by
  change blowUpToBase I y ∈ centreCompl I
  rw [h]
  exact genericPoint_notMem_supportSet I hI

/-- The blowup of an integral scheme in a nonzero ideal is birational. -/
theorem isBirational_blowUpToBase [IsIntegral X] (hI : I ≠ ⊥) :
    IsBirational (blowUpToBase I) := by
  have hint : IsIntegral (blowUp I) := isIntegral_blowUp I hI
  have hiso : IsIso (blowUpToBase I ∣_ centreCompl I) := isIso_blowUp_restrict_compl_support I
  have hdiff : genericPoints X \ I.supportSet = genericPoints X := by
    refine Set.Subset.antisymm Set.sdiff_subset fun z hz ↦ ⟨hz, ?_⟩
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hz
    exact hz ▸ genericPoint_notMem_supportSet I hI
  have hbij : Set.BijOn (blowUpToBase I) (genericPoints (blowUp I)) (genericPoints X) :=
    hdiff ▸ bijOn_genericPoints_blowUpToBase I
  refine isBirational_of_bijOn_of_isIso_stalkMap _ hbij ?_
  intro y hy
  have hyU : y ∈ blowUpToBase I ⁻¹ᵁ centreCompl I := by
    refine mem_preimage_centreCompl I hI ?_
    simpa [genericPoints_eq_singleton] using hbij.mapsTo hy
  have hstalk : IsIso ((blowUpToBase I ∣_ centreCompl I).stalkMap ⟨y, hyU⟩) :=
    ((isIso_iff_isIso_stalkMap (blowUpToBase I ∣_ centreCompl I)).mp hiso).2 ⟨y, hyU⟩
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap (blowUpToBase I) (centreCompl I) ⟨y, hyU⟩)).mp hstalk

end AlgebraicGeometry

end
