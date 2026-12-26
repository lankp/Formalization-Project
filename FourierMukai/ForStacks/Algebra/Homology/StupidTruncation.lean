/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import StacksFrontier.Algebra.Homology.StupidTruncation

/-!
# A complex is the colimit of its brutal truncations

For a cochain complex `K`, AxiomMath's `StacksDraft.StupidTruncation.stupidTruncTower K` is the
tower of the brutal truncations `σ^{≥-n} K`.  This file shows that `K` is the colimit of the
truncations with `n` a natural number.

## Main definitions

* `CochainComplex.stupidTruncCocone`: the cocone with point `K` on the truncations `σ^{≥-n} K`.
* `CochainComplex.isColimitStupidTruncCocone`: it is a colimit cocone.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape (embeddingUpIntGE)
open HomologicalComplex StacksDraft.StupidTruncation

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- The cocone with point `K` on the brutal truncations `σ^{≥0} K ⟶ σ^{≥-1} K ⟶ …`. -/
noncomputable def stupidTruncCocone :
    Cocone ((Nat.mono_cast (α := ℤ)).functor ⋙ stupidTruncTower K) where
  pt := K
  ι := { app := fun n ↦ ιStupidTrunc K (embeddingUpIntGE (-(n : ℤ)))
         naturality := fun _ _ f ↦ (stupidTruncGEMapLE_ι K
           (neg_le_neg (Nat.cast_le.2 (leOfHom f)))).trans (Category.comp_id _).symm }

/-- A complex is the colimit of its brutal truncations `σ^{≥-n}`: in each degree the truncations are
eventually equal to it. -/
noncomputable def isColimitStupidTruncCocone : IsColimit (stupidTruncCocone K) :=
  isColimitOfEval _ _ fun i ↦ by
    have hι (n : ℕ) (hn : i.natAbs ≤ n) : IsIso (((stupidTruncCocone K).ι.app n).f i) := by
      change IsIso ((ιStupidTrunc K (embeddingUpIntGE (-(n : ℤ)))).f i)
      rw [ιStupidTruncGE_f K _ i (by lia)]
      infer_instance
    have h : (((Nat.mono_cast (α := ℤ)).functor ⋙ stupidTruncTower K) ⋙
        eval C (.up ℤ) i).IsEventuallyConstantFrom i.natAbs := fun m f ↦ by
      have h₁ := hι _ le_rfl
      have h₂ := hι m (leOfHom f)
      have h₃ := congrArg (fun φ ↦ φ.f i) ((stupidTruncCocone K).w f)
      exact IsIso.of_isIso_fac_right h₃
    have : IsIso (((eval C (.up ℤ) i).mapCocone (stupidTruncCocone K)).ι.app i.natAbs) :=
      hι _ le_rfl
    exact h.isColimitOfIsIso _

end CochainComplex
