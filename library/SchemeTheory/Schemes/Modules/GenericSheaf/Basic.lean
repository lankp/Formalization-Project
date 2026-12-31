/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.Modules.GenericSheaf.Defs
import Mathlib.Algebra.Category.Grp.Zero
import SchemeTheory.Divisors.Chow.MeromorphicSheafComparison.GenericStalk

/-!
# The sections of the constant sheaf
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme

variable (Z : Scheme.{u}) [IsIntegral Z] (V : Type u) [AddCommGroup V] [Module Z.functionField V]

/-- The section given by an element of `V` is compatible with restriction. -/
@[simp]
theorem map_genericSection {U W : Z.Opens} (i : W ⟶ U) (v : V) :
    (genericSheaf Z V).presheaf.map i.op (genericSection Z V U v) = genericSection Z V W v :=
  rfl

/-- The constant sheaf has no nonzero section over the empty set. -/
theorem subsingleton_genericSheaf (U : Z.Opens) [hU : IsEmpty U] :
    Subsingleton Γ(genericSheaf Z V, U) := by
  obtain rfl : U = ⊥ := by
    ext x
    exact ⟨fun h ↦ (hU.false ⟨x, h⟩).elim, fun h ↦ h.elim⟩
  exact AddCommGrpCat.subsingleton_of_isZero
    ((TopCat.Sheaf.isTerminalOfEmpty ⟨_, (genericSheaf Z V).isSheaf⟩).isZero)

/-- The sections of the constant sheaf over a nonempty open subset are the elements of `V`. -/
theorem bijective_genericSection (U : Z.Opens) [Nonempty U] :
    Function.Bijective (genericSection Z V U) := by
  have h : Z.fromSpecStalk (genericPoint Z) ⁻¹ᵁ U = ⊤ := by
    refine top_le_iff.mp fun x _ ↦ ?_
    have hx : Z.fromSpecStalk (genericPoint Z) x ⤳ genericPoint Z :=
      (range_fromSpecStalk (x := genericPoint Z)).subset ⟨x, rfl⟩
    exact hx.mem_open U.isOpen (DCAG.Divisors.genericPoint_mem_of_nonempty U)
  have key : ∀ W : (Spec Z.functionField).Opens, W = ⊤ →
      Function.Bijective (tilde.toOpen (ModuleCat.of Z.functionField V) W) := by
    rintro _ rfl
    exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  exact key _ h

/-- A function on `U` acts on the constant sheaf through its germ at the generic point. -/
theorem smul_genericSection (U : Z.Opens) [Nonempty U] (r : Γ(Z, U)) (v : V) :
    r • genericSection Z V U v = genericSection Z V U (Z.germToFunctionField U r • v) := by
  have h : (Z.fromSpecStalk (genericPoint Z)).app U r =
      (Spec Z.functionField).presheaf.map (homOfLE le_top).op
        ((ΓSpecIso Z.functionField).inv (Z.germToFunctionField U r)) := by
    exact ConcreteCategory.congr_hom
      (fromSpecStalk_app (DCAG.Divisors.genericPoint_mem_of_nonempty U)) r
  let F := tilde (ModuleCat.of Z.functionField V)
  let W := Z.fromSpecStalk (genericPoint Z) ⁻¹ᵁ U
  let s : Γ(F, W) := genericSection Z V U v
  change (Z.fromSpecStalk (genericPoint Z)).app U r • s = _
  rw [h]
  exact ((tilde.toOpen (ModuleCat.of Z.functionField V) W).hom.map_smul _ v).symm

end AlgebraicGeometry.Scheme
