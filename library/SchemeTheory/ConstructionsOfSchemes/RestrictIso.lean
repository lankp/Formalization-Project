/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RestrictIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Checking that a restricted morphism is an isomorphism on an open cover

Let `f : X ⟶ Y` be a morphism of schemes and let `Ω : Y.Opens`. The property of the restriction
`f ∣_ Ω : (f ⁻¹ᵁ Ω).toScheme ⟶ Ω.toScheme` being an isomorphism is Zariski-local on `Ω`: it may be
checked on any family of opens whose supremum is `Ω`, with no quasi-compactness or affineness
assumption on `Ω` itself.

## Main results

* `DCAG.RestrictIso.isIso_morphismRestrict_of_le`: `IsIso (f ∣_ Ω)` descends to any smaller open.

## Implementation notes

The locality statements are instances of the general machinery for properties that are local at the
target, applied to `MorphismProperty.isomorphisms Scheme`, which carries an
`AlgebraicGeometry.IsZariskiLocalAtTarget` instance from `Mathlib/AlgebraicGeometry/Gluing.lean`.
The only glue needed is the arrow isomorphism
`DCAG.RestrictIso.morphismRestrictRestrictLE`, identifying a double restriction
`f ∣_ Ω ∣_ (Ω.ι ⁻¹ᵁ V)` with the single restriction `f ∣_ V` when `V ≤ Ω`.
-/

@[expose] public section

namespace DCAG.RestrictIso

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe u

noncomputable section

/-! ### Double restrictions along an inclusion of opens -/

/-- If `V ≤ Ω` are opens of a scheme `X`, then the open `Ω.ι ⁻¹ᵁ V` of `Ω` has image `V` in `X`. -/
lemma ι_image_ι_preimage_of_le {X : Scheme.{u}} {V Ω : X.Opens} (hle : V ≤ Ω) :
    Ω.ι ''ᵁ (Ω.ι ⁻¹ᵁ V) = V := by
  simp [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hle]

/-- For `V ≤ Ω` opens of the target of `f : X ⟶ Y`, restricting `f` to `Ω` and then further to the
open `Ω.ι ⁻¹ᵁ V` of `Ω` gives the same arrow, up to isomorphism, as restricting `f` to `V`
directly. -/
def morphismRestrictRestrictLE {X Y : Scheme.{u}} (f : X ⟶ Y) {V Ω : Y.Opens} (hle : V ≤ Ω) :
    Arrow.mk (f ∣_ Ω ∣_ Ω.ι ⁻¹ᵁ V) ≅ Arrow.mk (f ∣_ V) :=
  morphismRestrictRestrict f Ω _ ≪≫ morphismRestrictEq f (ι_image_ι_preimage_of_le hle)

/-! ### Locality of `IsIso (f ∣_ Ω)` in `Ω` -/

/-- For `V ≤ Ω`, the double restriction `f ∣_ Ω ∣_ Ω.ι ⁻¹ᵁ V` is an isomorphism iff `f ∣_ V` is. -/
private theorem isIso_restrict_restrict_iff {X Y : Scheme.{u}} (f : X ⟶ Y) {V Ω : Y.Opens}
    (hle : V ≤ Ω) : IsIso (f ∣_ Ω ∣_ Ω.ι ⁻¹ᵁ V) ↔ IsIso (f ∣_ V) :=
  (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrictLE f hle)

/-- Being an isomorphism after restriction to an open `Ω` of the target passes to any smaller
open. -/
theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {V Ω : Y.Opens}
    (hle : V ≤ Ω) (h : IsIso (f ∣_ Ω)) : IsIso (f ∣_ V) :=
  (isIso_restrict_restrict_iff f hle).1
    (IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) h _)

end

end DCAG.RestrictIso
