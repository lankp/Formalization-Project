/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.QuasiIso

/-!
# Quasi-isomorphisms of short complexes of modules, on elements

A morphism of short complexes of modules is a quasi-isomorphism if and only if it reflects
boundaries and is surjective on homology classes, stated on elements.

## Main results

* `CategoryTheory.ShortComplex.exists_f_eq_of_quasiIso`: a cycle whose image is a boundary is a
  boundary.
* `CategoryTheory.ShortComplex.exists_f_eq_sub_of_quasiIso`: every cycle of the target is the
  image of a cycle up to a boundary.
* `CategoryTheory.ShortComplex.quasiIso_of_forall_exists`: the converse.

## Tags

short complex, quasi-isomorphism, module
-/

public section

universe u w

open CategoryTheory

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] {S T : ShortComplex (ModuleCat.{w} R)}

/-- A quasi-isomorphism of short complexes of modules reflects boundaries: a cycle of the source
whose image is a boundary is a boundary. -/
theorem exists_f_eq_of_quasiIso (a : S ⟶ T) [QuasiIso a] {x : S.X₂} (hx : S.g x = 0)
    {y : T.X₁} (hy : T.f y = a.τ₂ x) : ∃ z : S.X₁, S.f z = x := by
  let γ := leftHomologyMapData a S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData
  have hH : Function.Bijective γ.φH :=
    (ConcreteCategory.isIso_iff_bijective _).1 (γ.quasiIso_iff.1 inferInstance)
  let k : LinearMap.ker S.g.hom := ⟨x, hx⟩
  have hk : (LinearMap.ker T.g.hom).subtype (γ.φK k) = a.τ₂ x := congr($(γ.commi) k)
  have h0 : γ.φH ((LinearMap.range S.moduleCatToCycles).mkQ k) = 0 :=
    congr($(γ.commπ) k).trans
      ((Submodule.Quotient.mk_eq_zero _).2 ⟨y, Subtype.ext (hy.trans hk.symm)⟩)
  have h1 := hH.1 (h0.trans (map_zero _).symm)
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  exact ⟨z, congrArg Subtype.val hz⟩

/-- A quasi-isomorphism of short complexes of modules is surjective on homology classes: every
cycle of the target is the image of a cycle of the source up to a boundary. -/
theorem exists_f_eq_sub_of_quasiIso (a : S ⟶ T) [QuasiIso a] {y : T.X₂} (hy : T.g y = 0) :
    ∃ x : S.X₂, S.g x = 0 ∧ ∃ z : T.X₁, T.f z = y - a.τ₂ x := by
  let γ := leftHomologyMapData a S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData
  have hH : Function.Bijective γ.φH :=
    (ConcreteCategory.isIso_iff_bijective _).1 (γ.quasiIso_iff.1 inferInstance)
  let k' : LinearMap.ker T.g.hom := ⟨y, hy⟩
  obtain ⟨c, hc⟩ := hH.2 ((LinearMap.range T.moduleCatToCycles).mkQ k')
  obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ c
  have hk : (LinearMap.ker T.g.hom).subtype (γ.φK k) = a.τ₂ k.1 := congr($(γ.commi) k)
  have h1 : (LinearMap.range T.moduleCatToCycles).mkQ (γ.φK k) =
      (LinearMap.range T.moduleCatToCycles).mkQ k' := congr($(γ.commπ) k).symm.trans hc
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).1 h1.symm
  exact ⟨k.1, k.2, z, (congrArg Subtype.val hz).trans (congrArg (y - ·) hk)⟩

/-- A morphism of short complexes of modules which reflects boundaries and is surjective on homology
classes is a quasi-isomorphism. -/
theorem quasiIso_of_forall_exists (a : S ⟶ T)
    (hinj : ∀ x : S.X₂, S.g x = 0 → ∀ y : T.X₁, T.f y = a.τ₂ x → ∃ z : S.X₁, S.f z = x)
    (hsurj : ∀ y : T.X₂, T.g y = 0 → ∃ x : S.X₂, S.g x = 0 ∧ ∃ z : T.X₁, T.f z = y - a.τ₂ x) :
    QuasiIso a := by
  let γ := leftHomologyMapData a S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData
  have hk (k : LinearMap.ker S.g.hom) :
      (LinearMap.ker T.g.hom).subtype (γ.φK k) = a.τ₂ k.1 := congr($(γ.commi) k)
  have hπ (k : LinearMap.ker S.g.hom) :
      γ.φH ((LinearMap.range S.moduleCatToCycles).mkQ k) =
        (LinearMap.range T.moduleCatToCycles).mkQ (γ.φK k) := congr($(γ.commπ) k)
  refine γ.quasiIso_iff.2 ((ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun c ↦ ?_⟩)
  · refine (injective_iff_map_eq_zero γ.φH.hom).2 fun c hc ↦ ?_
    obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 ((hπ k).symm.trans hc)
    obtain ⟨z, hz⟩ := hinj k.1 k.2 y ((congrArg Subtype.val hy).trans (hk k))
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, Subtype.ext hz⟩
  · obtain ⟨k', rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨x, hx, z, hz⟩ := hsurj k'.1 k'.2
    refine ⟨(LinearMap.range S.moduleCatToCycles).mkQ ⟨x, hx⟩, (hπ _).trans ?_⟩
    let l : LinearMap.ker T.g.hom := γ.φK ⟨x, hx⟩
    have h : k' - l ∈ LinearMap.range T.moduleCatToCycles :=
      ⟨z, Subtype.ext (hz.trans (congrArg (k'.1 - ·) (hk ⟨x, hx⟩).symm))⟩
    exact ((Submodule.Quotient.eq _).2 h).symm

end CategoryTheory.ShortComplex
