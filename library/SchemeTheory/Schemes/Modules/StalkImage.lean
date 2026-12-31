/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.Schemes.Modules.StalkImage.Defs
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# The image of a stalk in the stalk at a generalization

Let `M` be a module on a scheme `Z` and `x` a generalization of a point `z`.  The localization map
`M_z → M_x` is additive and semilinear for the localization map `𝒪_{Z,z} → 𝒪_{Z,x}`.  Its image is
in general not isomorphic to `M_z`, for instance if `M` has torsion.

## Tags

stalk, localization, specialization
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Z : Scheme.{u}} (M : Z.Modules) {x z : Z}

variable {M} in
theorem mem_stalkImage_iff {h : x ⤳ z} {m : M.presheaf.stalk x} :
    m ∈ M.stalkImage h ↔ ∃ n, M.presheaf.stalkSpecializes h n = m :=
  .rfl

/-- The germs at `x` of the sections of `M` near `z` lie in the image of `M_z`. -/
theorem stalkSpecializes_mem_stalkImage (h : x ⤳ z) (n : M.presheaf.stalk z) :
    M.presheaf.stalkSpecializes h n ∈ M.stalkImage h :=
  ⟨n, rfl⟩

variable {M} in
/-- The image of `M_z` in `M_x` is stable under the elements of `𝒪_{Z,z}`. -/
theorem smul_mem_stalkImage {h : x ⤳ z} (r : Z.presheaf.stalk z) {m : M.presheaf.stalk x}
    (hm : m ∈ M.stalkImage h) : Z.presheaf.stalkSpecializes h r • m ∈ M.stalkImage h := by
  obtain ⟨n, rfl⟩ := hm
  exact ⟨r • n, DCAG.ModuleStalkSpecialization.stalkSpecializes_smul M h r n⟩

theorem stalkCongrEquiv_apply (h : x = z) (m : M.presheaf.stalk x) :
    M.stalkCongrEquiv h m = M.presheaf.stalkSpecializes (specializes_of_eq h.symm) m :=
  rfl

theorem stalkCongrEquiv_smul (h : x = z) (r : Z.presheaf.stalk x) (m : M.presheaf.stalk x) :
    M.stalkCongrEquiv h (r • m) =
      Z.presheaf.stalkSpecializes (specializes_of_eq h.symm) r • M.stalkCongrEquiv h m :=
  DCAG.ModuleStalkSpecialization.stalkSpecializes_smul M _ r m

end AlgebraicGeometry.Scheme.Modules
