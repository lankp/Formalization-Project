/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Schemes.Modules.GenericSheaf
public import SchemeTheory.Varieties.FunctionField.RegularAt

/-!
# Maps from subsheaves of a constant sheaf to the structure sheaf

Let `Z` be an integral scheme, `V` a vector space over its function field and `β` a nonzero element
of `V`.  A submodule `N` of the constant sheaf `V` whose sections are, at every point `z`, of the
form `c • β` with `c` in the local ring at `z` has a map to the structure sheaf that sends `c • β`
to `c`.

## Main results

* `AlgebraicGeometry.Scheme.exists_cosection_genericSheaf`: this map.

## Tags

integral scheme, constant sheaf, function field
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme

/-- A module has no nonzero section over the empty set. -/
private theorem Modules.subsingleton_of_isEmpty {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    [hU : IsEmpty U] : Subsingleton Γ(M, U) := by
  obtain rfl : U = ⊥ := by
    ext x
    exact ⟨fun h ↦ (hU.false ⟨x, h⟩).elim, fun h ↦ h.elim⟩
  exact Module.subsingleton Γ(X, ⊥) _

variable {Z : Scheme.{u}} [IsIntegral Z] {V : Type u} [AddCommGroup V] [Module Z.functionField V]

/-- If an element `v` of `V` is at every point of `U` the product of `β` with an element of the
local ring, then it is the product of `β` with a function on `U`. -/
private theorem exists_germToFunctionField_smul_eq {β : V} (hβ : β ≠ 0) (U : Z.Opens) [Nonempty U]
    {v : V} (h : ∀ z ∈ U, ∃ c ∈ Z.regularAt z, c • β = v) :
    ∃ a : Γ(Z, U), Z.germToFunctionField U a • β = v := by
  choose! c hc hcv using h
  obtain ⟨z, hz⟩ := ‹Nonempty U›
  have h1 (y) (hy : y ∈ U) : c y = c z :=
    smul_left_injective _ hβ ((hcv y hy).trans (hcv z hz).symm)
  obtain ⟨a, ha⟩ := exists_germToFunctionField_eq_of_forall_mem_regularAt (g := c z)
    fun y hy ↦ h1 y hy ▸ hc y hy
  exact ⟨a, by rw [ha, hcv z hz]⟩

/-- Let `N` be a submodule of the constant sheaf `V` and `β` a nonzero element of `V`.  If every
section of `N` near a point `z` is `c • β` for some `c` in the local ring at `z`, then there is a
map from `N` to the structure sheaf that sends a section `c • β` to `c`. -/
theorem exists_cosection_genericSheaf (N : SheafOfModules.Submodule (genericSheaf Z V)) {β : V}
    (hβ : β ≠ 0) (h : ∀ (U : Z.Opens) (v : V), genericSection Z V U v ∈ N.obj (op U) →
      ∀ z ∈ U, ∃ c ∈ Z.regularAt z, c • β = v) :
    ∃ Λ : genericSubsheaf N ⟶ Z.unitModule,
      ∀ (U : Z.Opens) [Nonempty U] (v : V) (hv : genericSection Z V U v ∈ N.obj (op U)),
        Z.germToFunctionField U (Λ.app U (genericSubsheafSection N hv)) • β = v := by
  let ψ : Z.unitModule ⟶ genericSheaf Z V := Modules.unitHomEquivTop _ (genericSection Z V ⊤ β)
  have hψ (U : Z.Opens) [Nonempty U] (a : Γ(Z, U)) :
      ψ.app U a = genericSection Z V U (Z.germToFunctionField U a • β) := by
    have h : ψ.app U a = a • genericSection Z V U β := rfl
    exact h.trans (smul_genericSection Z V U a β)
  have hψ' (U : Z.Opens) : Function.Injective (ψ.app U) := by
    obtain hU | hU := isEmpty_or_nonempty U
    · have := Modules.subsingleton_of_isEmpty Z.unitModule U
      exact Function.injective_of_subsingleton _
    intro a a' haa
    have h1 := (bijective_genericSection Z V U).1 ((hψ U a).symm.trans (haa.trans (hψ U a')))
    exact Z.germToFunctionField_injective U (smul_left_injective _ hβ h1)
  have : Mono ψ := by
    refine Preadditive.mono_of_cancel_zero _ fun {P} g hg ↦ ?_
    ext U s
    exact hψ' U ((congr(($hg).app U s)).trans (map_zero _).symm)
  have h0 : genericSubsheafι N ≫ Limits.cokernel.π ψ = 0 := by
    ext U s
    obtain hU | hU := isEmpty_or_nonempty U
    · exact (Modules.subsingleton_of_isEmpty _ U).elim _ _
    obtain ⟨v, hv, rfl⟩ := exists_genericSubsheafSection_eq N s
    obtain ⟨a, ha⟩ := exists_germToFunctionField_smul_eq hβ U (h U v hv)
    change (Limits.cokernel.π ψ).app U (genericSection Z V U v) = 0
    rw [← ha, ← hψ]
    exact congr($(Limits.cokernel.condition ψ).app U a)
  refine ⟨Abelian.monoLift ψ _ h0, fun U _ v hv ↦ ?_⟩
  have h1 : ψ.app U ((Abelian.monoLift ψ _ h0).app U (genericSubsheafSection N hv)) =
      genericSection Z V U v :=
    congr($(Abelian.monoLift_comp ψ _ h0).app U (genericSubsheafSection N hv))
  exact (bijective_genericSection Z V U).1 ((hψ U _).symm.trans h1)

end AlgebraicGeometry.Scheme
