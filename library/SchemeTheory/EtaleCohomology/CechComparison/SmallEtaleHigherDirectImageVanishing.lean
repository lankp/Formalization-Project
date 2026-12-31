/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/
SmallEtaleHigherDirectImageVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The covering of an open by its affine opens

## Main definitions

* `AlgebraicGeometry.affineOpensPresieve`: the affine opens contained in an open, as a presieve.

## Main results

* `AlgebraicGeometry.generate_affineOpensPresieve_mem`: they form a covering.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (S : Scheme.{u})

/-- The affine opens of `S` contained in an open `V`, as a presieve on `V`. -/
def affineOpensPresieve (V : S.Opens) : Presieve V :=
  fun W _ ↦ IsAffineOpen W

/-- The affine opens contained in an open `V` cover `V`. -/
theorem generate_affineOpensPresieve_mem (V : S.Opens) :
    Sieve.generate (affineOpensPresieve S V) ∈ Opens.grothendieckTopology S V := by
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
  exact ⟨W, homOfLE hWV, ⟨W, 𝟙 W, homOfLE hWV, hW, by simp⟩, hxW⟩

end AlgebraicGeometry
