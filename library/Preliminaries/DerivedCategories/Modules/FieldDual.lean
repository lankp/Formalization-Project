/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Preliminaries.DerivedCategories.DerivedCategory.InjectiveRepresents

/-!
# Complexes over a field with no morphisms to the field

Over a field `R`, the group `Hom(M, R[n])` of `D(R)` is the dual of `H^{-n}(M)`, because `R` is an
injective module.  A vector space with zero dual is zero, so `H^{-n}(M) = 0` when every morphism
`M ⟶ R[n]` is zero.

## Main results

* `DerivedCategory.isZero_homology_of_forall_hom_single_shift_eq_zero`: the vanishing of
  `H^{-n}(M)`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace DerivedCategory

/-- Over a field `R`, a complex `M` of `D(R)` with only zero morphisms to `R[n]` has
`H^{-n}(M) = 0`: `Hom(M, R[n])` is the dual of `H^{-n}(M)`, as `R` is injective
(`DerivedCategory.homologyToSingleShiftAddEquiv`). -/
theorem isZero_homology_of_forall_hom_single_shift_eq_zero {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (hR : IsField R)
    (M : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (h : ∀ f : M ⟶ ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦n⟧, f = 0) :
    IsZero ((homologyFunctor (ModuleCat.{u} R) (-n)).obj M) := by
  let _ : Field R := hR.toField
  have := Module.injective_of_isSemisimpleRing R R
  have : Injective (ModuleCat.of R R) := Module.injective_object_of_injective_module R R
  let e := homologyToSingleShiftAddEquiv M (ModuleCat.of R R) n
  have h2 (φ : (homologyFunctor (ModuleCat.{u} R) (-n)).obj M ⟶ ModuleCat.of R R) : φ = 0 := by
    rw [← e.apply_symm_apply φ, h (e.symm φ), map_zero]
  have hv (v : (homologyFunctor (ModuleCat.{u} R) (-n)).obj M) : v = 0 :=
    (Module.forall_dual_apply_eq_zero_iff R v).1 fun ψ ↦
      congrArg (fun g ↦ g.hom v) (h2 (ModuleCat.ofHom ψ))
  have : Subsingleton ((homologyFunctor (ModuleCat.{u} R) (-n)).obj M) :=
    ⟨fun v w ↦ (hv v).trans (hv w).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end DerivedCategory
