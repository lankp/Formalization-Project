/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleSpecGammaAdditive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Global sections on an affine scheme are additive

## Main results

* `AlgebraicGeometry.moduleSpecΓFunctor_additive`
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Global sections of `𝒪_{Spec R}`-modules is an additive functor. -/
instance moduleSpecΓFunctor_additive (R : CommRingCat.{u}) :
    (moduleSpecΓFunctor (R := R)).Additive where
  map_add := rfl

end AlgebraicGeometry
