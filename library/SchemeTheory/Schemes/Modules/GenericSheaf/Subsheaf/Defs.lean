/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import SchemeTheory.Schemes.Modules.GenericSheaf.Basic

/-!
# Subsheaves of the constant sheaf

## Main definitions

* `AlgebraicGeometry.Scheme.stalkwiseSubmodule`: for a set `S` of points and an
  `𝒪_{Z,z}`-submodule of `V` for every point `z`, the subsheaf of those elements of `V` over `U`
  that lie in the submodule at every point of `S` in `U`.
* `AlgebraicGeometry.Scheme.genericSubsheaf`: a submodule of the constant sheaf, as a module on `Z`.
* `AlgebraicGeometry.Scheme.genericSubsheafι`: the inclusion of a subsheaf into the constant sheaf.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme

variable (Z : Scheme.{u}) [IsIntegral Z] (V : Type u) [AddCommGroup V] [Module Z.functionField V]
variable {Z V}

/-- Let `S` be a set of points of `Z` and, for every point `z`, let `N z` be a subgroup of `V`
stable under `𝒪_{Z,z}`.  This is the subsheaf of the constant sheaf `V` whose sections over a
nonempty open subset `U` are the elements of `V` that lie in `N z` for every point `z` of `S` in
`U`. -/
noncomputable def stalkwiseSubmodule (S : Set Z) (N : Z → AddSubgroup V)
    (hN : ∀ (z : Z) (r : Z.presheaf.stalk z), ∀ v ∈ N z,
      algebraMap (Z.presheaf.stalk z) Z.functionField r • v ∈ N z) :
    SheafOfModules.Submodule (genericSheaf Z V) where
  obj U :=
    { carrier := {s | ∃ v : V, genericSection Z V U.unop v = s ∧ ∀ z ∈ S, z ∈ U.unop → v ∈ N z}
      add_mem' := by
        rintro _ _ ⟨v, rfl, hv⟩ ⟨w, rfl, hw⟩
        exact ⟨v + w, map_add _ _ _, fun z hz hzU ↦ add_mem (hv z hz hzU) (hw z hz hzU)⟩
      zero_mem' := ⟨0, map_zero _, fun z _ _ ↦ zero_mem _⟩
      smul_mem' := by
        rintro (r : Γ(Z, U.unop)) _ ⟨v, rfl, hv⟩
        obtain hU | hU := isEmpty_or_nonempty U.unop
        · exact ⟨v, (subsingleton_genericSheaf Z V U.unop).elim _ _, hv⟩
        refine ⟨Z.germToFunctionField U.unop r • v, (smul_genericSection Z V _ r v).symm,
          fun z hz hzU ↦ ?_⟩
        rw [← Z.algebraMap_germ_eq_germToFunctionField hzU r]
        exact hN z _ v (hv z hz hzU) }
  map := by
    rintro U W i _ ⟨v, rfl, hv⟩
    exact ⟨v, rfl, fun z hz hzW ↦ hv z hz (i.unop.le hzW)⟩
  isSheaf := by
    intro U s hs
    obtain hU | hU := isEmpty_or_nonempty U.unop
    · exact ⟨0, (subsingleton_genericSheaf Z V U.unop).elim _ _,
        fun z _ hzU ↦ (hU.false ⟨z, hzU⟩).elim⟩
    obtain ⟨v, rfl⟩ := (bijective_genericSection Z V U.unop).2 s
    refine ⟨v, rfl, fun z hz hzU ↦ ?_⟩
    obtain ⟨W, i, ⟨w, hw, h⟩, hzW⟩ := hs z hzU
    have : Nonempty W := ⟨⟨z, hzW⟩⟩
    have hwv : w = v := (bijective_genericSection Z V W).1 hw
    exact hwv ▸ h z hz hzW

/-- A submodule of the constant sheaf `V`, as a module on `Z`. -/
noncomputable def genericSubsheaf (N : SheafOfModules.Submodule (genericSheaf Z V)) : Z.Modules :=
  N.toSheafOfModules

/-- The inclusion of a submodule into the constant sheaf `V`. -/
noncomputable def genericSubsheafι (N : SheafOfModules.Submodule (genericSheaf Z V)) :
    genericSubsheaf N ⟶ genericSheaf Z V :=
  N.ι

end AlgebraicGeometry.Scheme
