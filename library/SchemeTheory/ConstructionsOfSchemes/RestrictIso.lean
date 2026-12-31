/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RestrictIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Restrictions of a morphism that are isomorphisms

Let `f : X ⟶ Y` be a morphism of schemes and `f ∣_ Ω` its restriction over an open `Ω` of `Y`.

## Main definitions

* `DCAG.RestrictIso.morphismRestrictRestrictLE`: for `V ≤ Ω`, restricting to `Ω` and then to `V` is
  restricting to `V`.

## Main results

* `DCAG.RestrictIso.isIso_morphismRestrict_of_le`: if `f ∣_ Ω` is an isomorphism and `V ≤ Ω`, so is
  `f ∣_ V`.
-/

@[expose] public section

namespace DCAG.RestrictIso

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe u

noncomputable section

/-- For opens `V ≤ Ω` of a scheme `X`, the image in `X` of `V`, as an open of `Ω`, is `V`. -/
lemma ι_image_ι_preimage_of_le {X : Scheme.{u}} {V Ω : X.Opens} (hle : V ≤ Ω) :
    Ω.ι ''ᵁ (Ω.ι ⁻¹ᵁ V) = V := by
  simp [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hle]

/-- For opens `V ≤ Ω` of `Y`, the isomorphism of arrows from the restriction of `f : X ⟶ Y` over `Ω`
and then over `V` to its restriction over `V`. -/
def morphismRestrictRestrictLE {X Y : Scheme.{u}} (f : X ⟶ Y) {V Ω : Y.Opens} (hle : V ≤ Ω) :
    Arrow.mk (f ∣_ Ω ∣_ Ω.ι ⁻¹ᵁ V) ≅ Arrow.mk (f ∣_ V) :=
  morphismRestrictRestrict f Ω _ ≪≫ morphismRestrictEq f (ι_image_ι_preimage_of_le hle)

/-- For `V ≤ Ω`, the restriction of `f ∣_ Ω` over `V` is an isomorphism if and only if `f ∣_ V`
is. -/
private theorem isIso_restrict_restrict_iff {X Y : Scheme.{u}} (f : X ⟶ Y) {V Ω : Y.Opens}
    (hle : V ≤ Ω) : IsIso (f ∣_ Ω ∣_ Ω.ι ⁻¹ᵁ V) ↔ IsIso (f ∣_ V) :=
  (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrictLE f hle)

/-- If the restriction of `f` over `Ω` is an isomorphism, so is its restriction over every `V ≤
Ω`. -/
theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {V Ω : Y.Opens}
    (hle : V ≤ Ω) (h : IsIso (f ∣_ Ω)) : IsIso (f ∣_ V) :=
  (isIso_restrict_restrict_iff f hle).1
    (IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) h _)

end

end DCAG.RestrictIso
