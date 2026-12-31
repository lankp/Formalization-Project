/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FinitePresentationDegreeMinusOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Sheaves of modules of finite presentation

## Main results

* `SheafOfModules.IsFinitePresentation.of_iso`: finite presentation is invariant under isomorphism.
-/

public section

open CategoryTheory

namespace SheafOfModules

universe u v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ Y, HasSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules isomorphic to one of finite presentation is of finite presentation. -/
theorem IsFinitePresentation.of_iso {M N : SheafOfModules.{u} R}
    (h : M.IsFinitePresentation) (e : M ≅ N) : N.IsFinitePresentation := by
  obtain ⟨σ, hσ⟩ := h.exists_quasicoherentData
  exact ⟨σ.ofIsIso e.hom, inferInstance⟩

end SheafOfModules
