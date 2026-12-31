/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/MapToFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Morphisms from a limit into a scheme of finite type over the integers

Let `T = lim T_i` be a limit of schemes of finite type over the integers over a directed set, with
affine transition morphisms, and let `Y` be of finite type over the integers. Every morphism `T ⟶ Y`
factors through a stage, and two such factorizations agree at a later stage.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The terminal scheme `Spec (ULift ℤ)` is locally Noetherian. -/
instance isLocallyNoetherian_terminal : IsLocallyNoetherian (⊤_ Scheme.{u}) := by
  let e : (⊤_ Scheme.{u}) ≅ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
    (specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal).symm
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  exact LocallyOfFiniteType.isLocallyNoetherian e.hom

end AlgebraicGeometry
