/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.Schemes.Modules.GenericSheaf.Basic
public import SchemeTheory.Schemes.Modules.GenericSheaf.Defs
public import SchemeTheory.Schemes.Modules.GenericSheaf.Subsheaf.Defs
import Mathlib.Algebra.Category.Grp.Zero
import SchemeTheory.Divisors.Chow.MeromorphicSheafComparison.GenericStalk

/-!
# Subsheaves of a constant sheaf on an integral scheme

Let `Z` be an integral scheme and `V` a vector space over its function field.  The constant sheaf
`V` on `Z` is an `𝒪_Z`-module: the pushforward of `V` from the generic point.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme

variable (Z : Scheme.{u}) [IsIntegral Z] (V : Type u) [AddCommGroup V] [Module Z.functionField V]
variable {Z V}

/-- An element of `V` is a section over `U` of the subsheaf given by the subgroups `N z` if and only
if it lies in `N z` for every point `z` of `S` in `U`. -/
theorem genericSection_mem_stalkwiseSubmodule_iff {S : Set Z} {N : Z → AddSubgroup V}
    {hN : ∀ (z : Z) (r : Z.presheaf.stalk z), ∀ v ∈ N z,
      algebraMap (Z.presheaf.stalk z) Z.functionField r • v ∈ N z}
    {U : Z.Opens} [Nonempty U] {v : V} :
    genericSection Z V U v ∈ (stalkwiseSubmodule S N hN).obj (op U) ↔
      ∀ z ∈ S, z ∈ U → v ∈ N z := by
  refine ⟨?_, fun h ↦ ⟨v, rfl, h⟩⟩
  rintro ⟨w, hw, h⟩
  rwa [← (bijective_genericSection Z V U).1 hw]

/-- Inclusion of subsheaves of the constant sheaf `V` is tested on the elements of `V`. -/
theorem obj_le_of_forall_genericSection_mem {M N : SheafOfModules.Submodule (genericSheaf Z V)}
    (h : ∀ (U : Z.Opens) [Nonempty U] (v : V),
      genericSection Z V U v ∈ M.obj (op U) → genericSection Z V U v ∈ N.obj (op U))
    (U : Z.Opensᵒᵖ) : M.obj U ≤ N.obj U := by
  obtain ⟨U⟩ := U
  intro s hs
  obtain hU | hU := isEmpty_or_nonempty U
  · have := subsingleton_genericSheaf Z V U
    exact Subsingleton.elim (α := Γ(genericSheaf Z V, U)) 0 s ▸ Submodule.zero_mem _
  · obtain ⟨v, rfl⟩ := (bijective_genericSection Z V U).2 s
    exact h U v hs

/-- Equality of subsheaves of the constant sheaf `V` is tested on the elements of `V`. -/
theorem submodule_ext_of_forall_genericSection_mem_iff
    {M N : SheafOfModules.Submodule (genericSheaf Z V)}
    (h : ∀ (U : Z.Opens) [Nonempty U] (v : V),
      genericSection Z V U v ∈ M.obj (op U) ↔ genericSection Z V U v ∈ N.obj (op U)) : M = N :=
  SheafOfModules.Submodule.ext <| PresheafOfModules.Submodule.ext fun U ↦
    (obj_le_of_forall_genericSection_mem (fun U _ v ↦ (h U v).mp) U).antisymm
      (obj_le_of_forall_genericSection_mem (fun U _ v ↦ (h U v).mpr) U)

/-- The section of a submodule of the constant sheaf `V` given by an element of `V`. -/
noncomputable def genericSubsheafSection (N : SheafOfModules.Submodule (genericSheaf Z V))
    {U : Z.Opens} {v : V} (hv : genericSection Z V U v ∈ N.obj (op U)) : Γ(genericSubsheaf N, U) :=
  (⟨_, hv⟩ : N.obj (op U))

/-- The inclusion sends the section given by an element of `V` to the section it gives of the
constant sheaf. -/
@[simp]
theorem genericSubsheafι_app (N : SheafOfModules.Submodule (genericSheaf Z V)) {U : Z.Opens} {v : V}
    (hv : genericSection Z V U v ∈ N.obj (op U)) :
    (genericSubsheafι N).app U (genericSubsheafSection N hv) = genericSection Z V U v :=
  rfl

/-- The inclusion of a submodule into the constant sheaf is injective on sections. -/
theorem injective_genericSubsheafι_app (N : SheafOfModules.Submodule (genericSheaf Z V))
    (U : Z.Opens) : Function.Injective ((genericSubsheafι N).app U) :=
  Subtype.val_injective (p := (· ∈ N.obj (op U)))

/-- The image on sections of the inclusion of a submodule into the constant sheaf. -/
theorem mem_range_genericSubsheafι_app_iff (N : SheafOfModules.Submodule (genericSheaf Z V))
    (U : Z.Opens) (s : Γ(genericSheaf Z V, U)) :
    s ∈ Set.range ((genericSubsheafι N).app U) ↔ s ∈ N.obj (op U) :=
  ⟨fun ⟨x, hx⟩ ↦ hx ▸ (show N.obj (op U) from x).2, fun h ↦ ⟨(⟨s, h⟩ : N.obj (op U)), rfl⟩⟩

/-- Every section over a nonempty open subset of a submodule of the constant sheaf `V` is given by
an element of `V`. -/
theorem exists_genericSubsheafSection_eq (N : SheafOfModules.Submodule (genericSheaf Z V))
    {U : Z.Opens} [Nonempty U] (s : Γ(genericSubsheaf N, U)) :
    ∃ (v : V) (hv : genericSection Z V U v ∈ N.obj (op U)), genericSubsheafSection N hv = s := by
  obtain ⟨s, hs⟩ := (show N.obj (op U) from s)
  obtain ⟨v, rfl⟩ := (bijective_genericSection Z V U).2 s
  exact ⟨v, hs, rfl⟩

end AlgebraicGeometry.Scheme
