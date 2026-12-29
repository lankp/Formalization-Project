/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pushout/ThickeningPushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import SchemeTheory.MoreOnMorphisms.Thickenings
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pushouts along a thickening and an affine morphism: the affine local model

Let `i : X ⟶ X'` be a thickening of schemes and `f : X ⟶ Y` an affine morphism.
[Stacks Project, Tag 07RT] asserts that the pushout `Y' = Y ⨿_X X'` exists in the category of
schemes, that `Y ⟶ Y'` is again a thickening, that the pushout square is simultaneously
cartesian, and that `𝒪_{Y'} = 𝒪_Y ×_{f_*𝒪_X} f'_*𝒪_{X'}`.

This file proves these assertions when `X'` and `Y` are affine, the last one on global sections,
with pushout `Spec (Γ(Y, ⊤) ×_{Γ(X, ⊤)} Γ(X', ⊤))`; all but the second need only that `i` is a
closed immersion.

## Main definitions

* `DCAG.Thickenings.IsThickening.homeomorph` is the homeomorphism of underlying spaces induced
  by a thickening, and `DCAG.Thickenings.IsThickening.opensCongr` the resulting order
  isomorphism of lattices of opens.

## Main results

* `DCAG.Thickenings.IsThickening.isHomeomorph`: a thickening is a homeomorphism on points.
* `DCAG.Thickenings.IsThickening.morphismRestrict` and
  `DCAG.Thickenings.IsThickening.iff_of_iSup_eq_top`: being a thickening is Zariski-local at the
  ambient scheme, packaged as the instance
  `DCAG.Thickenings.isThickening_isZariskiLocalAtTarget`.

## References

* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
* [Stacks Project, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD)
* [Stacks Project, Tag 07RT](https://stacks.math.columbia.edu/tag/07RT)
* [Stacks Project, Tag 0ET0](https://stacks.math.columbia.edu/tag/0ET0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Thickenings

variable {X X' : Scheme.{u}}

/-! ### The topology of a thickening -/

/-- A thickening is a homeomorphism on underlying spaces. -/
theorem IsThickening.isHomeomorph {i : X ⟶ X'} (hi : IsThickening i) : IsHomeomorph i.base :=
  have := hi.1
  isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding, hi.2⟩

/-- The homeomorphism between the underlying spaces of the two schemes of a thickening. -/
noncomputable def IsThickening.homeomorph {i : X ⟶ X'} (hi : IsThickening i) :
    (X : Type u) ≃ₜ (X' : Type u) :=
  IsHomeomorph.homeomorph _ hi.isHomeomorph

/-- The order isomorphism between the opens of `X` and the opens of `X'` induced by a thickening
`i : X ⟶ X'`. Its inverse is taking preimages along `i`. -/
noncomputable def IsThickening.opensCongr {i : X ⟶ X'} (hi : IsThickening i) :
    X.Opens ≃o X'.Opens :=
  hi.homeomorph.opensCongr

/-- The open of `X'` matching an open `U` of `X` has preimage `U`. -/
theorem IsThickening.preimage_opensCongr {i : X ⟶ X'} (hi : IsThickening i) (U : X.Opens) :
    i ⁻¹ᵁ hi.opensCongr U = U :=
  hi.opensCongr.symm_apply_apply U

/-- The open of `X'` matching the preimage of an open `U` of `X'` is `U` itself. -/
theorem IsThickening.opensCongr_preimage {i : X ⟶ X'} (hi : IsThickening i) (U : X'.Opens) :
    hi.opensCongr (i ⁻¹ᵁ U) = U :=
  hi.opensCongr.apply_symm_apply U

/-- A thickening restricts to a thickening over any open of the ambient scheme. -/
theorem IsThickening.morphismRestrict {i : X ⟶ X'} (hi : IsThickening i) (V' : X'.Opens) :
    IsThickening (i ∣_ V') :=
  have : IsClosedImmersion i := hi.1
  have : Surjective i := ⟨hi.2⟩
  ⟨IsZariskiLocalAtTarget.restrict ‹IsClosedImmersion i› V',
    (IsZariskiLocalAtTarget.restrict ‹Surjective i› V').surj⟩

/-- If `i` restricts to a thickening over each member of a family of opens covering the ambient
scheme, then `i` is a thickening. -/
theorem IsThickening.of_iSup_eq_top {i : X ⟶ X'} {ι : Type*} (V' : ι → X'.Opens)
    (hV' : iSup V' = ⊤) (H : ∀ j, IsThickening (i ∣_ V' j)) : IsThickening i :=
  ⟨IsZariskiLocalAtTarget.of_iSup_eq_top V' hV' fun j ↦ (H j).1,
    (IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Surjective) V' hV' fun j ↦ ⟨(H j).2⟩).surj⟩

/-- Being a thickening is a Zariski-local-at-target morphism property. -/
instance isThickening_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@IsThickening : MorphismProperty Scheme.{u}) :=
  IsZariskiLocalAtTarget.mk' (fun _i V' hi ↦ hi.morphismRestrict V')
    (fun _i _ι V' hV' H ↦ IsThickening.of_iSup_eq_top V' hV' H)

end DCAG.Thickenings

end
