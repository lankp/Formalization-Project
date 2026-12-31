/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/IsomorphismOffCenter/Bijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.IsomorphismOffCenter.Basic

/-!
# The blowup morphism is bijective away from its centre

Let `I` be a quasi-coherent ideal sheaf on a scheme `X`. Over the complement of the closed subscheme
cut out by `I` the blowup morphism is bijective on points.

## Main results

* `AlgebraicGeometry.exists_blowUpToBase_eq_of_notMem_support`: the blowup morphism is surjective
  over the complement of its centre
* `AlgebraicGeometry.blowUpToBase_injective_of_notMem_support`: the blowup morphism is injective
  over the complement of its centre

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

universe u

variable {X : Scheme.{u}}

/-- The restriction of the blowup morphism over the complement of the support of `I` is bijective,
being an isomorphism. -/
private theorem bijective_blowUpToBase_restrict_compl_support (I : X.IdealSheafData) :
    Function.Bijective
      (blowUpToBase I ∣_ (⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩ : X.Opens)) := by
  have hiso := isIso_blowUp_restrict_compl_support I
  simpa only [Scheme.coe_homeoOfIso, asIso_hom] using
    (Scheme.homeoOfIso (asIso (blowUpToBase I ∣_
      (⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩ : X.Opens)))).bijective

/-- The blowup morphism is surjective over the complement of its centre. -/
theorem exists_blowUpToBase_eq_of_notMem_support (I : X.IdealSheafData) {x : X}
    (hx : x ∉ (I.support : Set X)) : ∃ y : blowUp I, blowUpToBase I y = x := by
  set V : X.Opens := ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩
  obtain ⟨y, hy⟩ := (bijective_blowUpToBase_restrict_compl_support I).2 ⟨x, hx⟩
  exact ⟨y.1, (morphismRestrict_base_coe (blowUpToBase I) V y).symm.trans
    (congrArg Subtype.val hy)⟩

/-- The blowup morphism is injective over the complement of its centre. -/
theorem blowUpToBase_injective_of_notMem_support (I : X.IdealSheafData) {y₁ y₂ : blowUp I}
    (hy : blowUpToBase I y₁ ∉ (I.support : Set X))
    (h : blowUpToBase I y₁ = blowUpToBase I y₂) : y₁ = y₂ := by
  set V : X.Opens := ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩
  have hy₂ : blowUpToBase I y₂ ∈ V := by
    change blowUpToBase I y₂ ∉ (I.support : Set X)
    rwa [← h]
  have heq : (blowUpToBase I ∣_ V) ⟨y₁, hy⟩ = (blowUpToBase I ∣_ V) ⟨y₂, hy₂⟩ :=
    Subtype.ext ((morphismRestrict_base_coe (blowUpToBase I) V ⟨y₁, hy⟩).trans
      (h.trans (morphismRestrict_base_coe (blowUpToBase I) V ⟨y₂, hy₂⟩).symm))
  exact congrArg Subtype.val ((bijective_blowUpToBase_restrict_compl_support I).1 heq)

end AlgebraicGeometry

end
