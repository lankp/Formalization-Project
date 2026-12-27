/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory
import FourierMukai.ForStacks.Homology.Perfect.ProjectiveDimension
import Mathlib.RingTheory.LocalRing.Module

/-!
# Complexes over a field

An object of the derived category of a field, bounded and with finite-dimensional cohomology, is
isomorphic to a bounded complex of finite-dimensional vector spaces.

## Main results

* `StacksDraft.Perfect.exists_iso_Q_obj_of_isField`: the statement above.

## Tags

derived category, vector space, perfect complex
-/

public section

open CategoryTheory

namespace StacksDraft.Perfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- Over a field, a bounded object of the derived category with finite-dimensional cohomology is
isomorphic to a bounded complex of finite free modules. -/
theorem exists_iso_Q_obj_of_isField {k : Type u} [CommRing k] (hk : IsField k)
    {K : DerivedCategory (ModuleCat.{u} k)}
    (hK : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} k ↦ Module.Finite k X) K) :
    ∃ (P : CochainComplex (ModuleCat.{u} k) ℤ) (a b : ℤ), P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ i, Module.Finite k (P.X i) ∧ Module.Free k (P.X i)) ∧
        Nonempty (K ≅ DerivedCategory.Q.obj P) := by
  let := hk.toField
  have hr : IsRegularRing k := inferInstance
  have hl : IsLocalRing k := inferInstance
  have hd : ringKrullDim k ≠ ⊤ := ringKrullDim_ne_top
  obtain ⟨P, a, b, h₁, h₂, h₃, h₄, e⟩ := isPerfect_of_isRegularRing hd hK
  exact ⟨P, a, b, h₁, h₂, fun i ↦ ⟨h₃ i, Module.free_of_flat_of_isLocalRing⟩, e⟩

end StacksDraft.Perfect
