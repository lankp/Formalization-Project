/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/PreimageComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Preimages of sets along a composite of morphisms of schemes

## Main results

* `AlgebraicGeometry.preimage_comp_base`
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The preimage of a set along a composite of morphisms of schemes is the iterated preimage. -/
theorem preimage_comp_base {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (Z : Set C) :
    (f ≫ g).base ⁻¹' Z = f.base ⁻¹' (g.base ⁻¹' Z) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]

end AlgebraicGeometry
