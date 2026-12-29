/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# The residue field of a quotient of a local ring

A surjection $R'\to R$ of local rings induces an isomorphism of residue fields.

## Main definitions

* `IsLocalRing.ResidueField.linearEquivOfSurjective`: the isomorphism, linear over $R'$.

## Tags

local ring, residue field
-/

@[expose] public section

namespace IsLocalRing.ResidueField

variable {R' R : Type*} [CommRing R'] [IsLocalRing R'] [CommRing R] [IsLocalRing R] [Algebra R' R]

/-- The isomorphism of residue fields induced by a surjection $R'\to R$ of local rings. -/
noncomputable def linearEquivOfSurjective (h : Function.Surjective (algebraMap R' R)) :
    ResidueField R' ≃ₗ[R'] ResidueField R :=
  have := h.isLocalHom
  LinearEquiv.ofBijective
    { map (algebraMap R' R) with
      map_smul' := fun r x ↦ by
        simp only [Algebra.smul_def, RingHom.id_apply]
        exact map_mul (map (algebraMap R' R)) _ _ }
    ⟨(map (algebraMap R' R)).injective, fun x ↦ by
      obtain ⟨x, rfl⟩ := residue_surjective x
      obtain ⟨r, rfl⟩ := h x
      exact ⟨residue R' r, rfl⟩⟩

/-- The isomorphism of residue fields on the class of an element of $R'$. -/
@[simp]
theorem linearEquivOfSurjective_residue (h : Function.Surjective (algebraMap R' R)) (r : R') :
    linearEquivOfSurjective h (residue R' r) = residue R (algebraMap R' R r) :=
  rfl

end IsLocalRing.ResidueField
