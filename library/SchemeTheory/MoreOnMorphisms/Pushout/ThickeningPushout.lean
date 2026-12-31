/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pushout/ThickeningPushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability

/-!
# The homeomorphism of a thickening

## Main definitions

* `DCAG.Thickenings.IsThickening.homeomorph`: the homeomorphism given by a thickening.
* `DCAG.Thickenings.IsThickening.opensCongr`: the isomorphism of the lattices of opens.

## Main results

* `DCAG.Thickenings.IsThickening.isHomeomorph`: a thickening is a homeomorphism.
* `DCAG.Thickenings.isThickening_isZariskiLocalAtTarget`: being a thickening is local on the target.

## References

* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
* [Stacks Project, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD)
* [Stacks Project, Tag 07RT](https://stacks.math.columbia.edu/tag/07RT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Thickenings

variable {X X' : Scheme.{u}}

/-! ### The topology of a thickening -/

/-- A thickening is a homeomorphism. -/
theorem IsThickening.isHomeomorph {i : X ⟶ X'} (hi : IsThickening i) : IsHomeomorph i.base :=
  have := hi.1
  isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding, hi.2⟩

/-- The homeomorphism `X ≃ₜ X'` given by a thickening. -/
noncomputable def IsThickening.homeomorph {i : X ⟶ X'} (hi : IsThickening i) :
    (X : Type u) ≃ₜ (X' : Type u) :=
  IsHomeomorph.homeomorph _ hi.isHomeomorph

/-- The isomorphism between the lattices of opens of `X` and `X'` given by a thickening; its inverse
takes inverse images. -/
noncomputable def IsThickening.opensCongr {i : X ⟶ X'} (hi : IsThickening i) :
    X.Opens ≃o X'.Opens :=
  hi.homeomorph.opensCongr

/-- The open of `X'` that corresponds to `U` has inverse image `U`. -/
theorem IsThickening.preimage_opensCongr {i : X ⟶ X'} (hi : IsThickening i) (U : X.Opens) :
    i ⁻¹ᵁ hi.opensCongr U = U :=
  hi.opensCongr.symm_apply_apply U

/-- The open of `X'` that corresponds to the inverse image of `U` is `U`. -/
theorem IsThickening.opensCongr_preimage {i : X ⟶ X'} (hi : IsThickening i) (U : X'.Opens) :
    hi.opensCongr (i ⁻¹ᵁ U) = U :=
  hi.opensCongr.apply_symm_apply U

/-- The restriction of a thickening over an open of the ambient scheme is a thickening. -/
theorem IsThickening.morphismRestrict {i : X ⟶ X'} (hi : IsThickening i) (V' : X'.Opens) :
    IsThickening (i ∣_ V') :=
  have : IsClosedImmersion i := hi.1
  have : Surjective i := ⟨hi.2⟩
  ⟨IsZariskiLocalAtTarget.restrict ‹IsClosedImmersion i› V',
    (IsZariskiLocalAtTarget.restrict ‹Surjective i› V').surj⟩

/-- A morphism is a thickening if its restrictions over the members of an open covering of the
target are. -/
theorem IsThickening.of_iSup_eq_top {i : X ⟶ X'} {ι : Type*} (V' : ι → X'.Opens)
    (hV' : iSup V' = ⊤) (H : ∀ j, IsThickening (i ∣_ V' j)) : IsThickening i :=
  ⟨IsZariskiLocalAtTarget.of_iSup_eq_top V' hV' fun j ↦ (H j).1,
    (IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Surjective) V' hV' fun j ↦ ⟨(H j).2⟩).surj⟩

/-- Being a thickening is local on the target. -/
instance isThickening_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@IsThickening : MorphismProperty Scheme.{u}) :=
  IsZariskiLocalAtTarget.mk' (fun _i V' hi ↦ hi.morphismRestrict V')
    (fun _i _ι V' hV' H ↦ IsThickening.of_iSup_eq_top V' hV' H)

end DCAG.Thickenings
