/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/FibreCycles/SectionRange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.Schemes.Chow.FibreCycles.ClosedSections

/-!
# The structure morphism of the relative projective line

The structure morphism `ℙ¹_S ⟶ S` of `DCAG.Chow.relativeProjectiveLine` is the first projection of
the pullback that defines it.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

variable {X S : Scheme.{u}} (f : X ⟶ S)
  (e : (⊤_ Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ))

/-- The structure morphism of `ℙ¹_S` is the first projection of the defining pullback. -/
theorem relativeProjectiveLine_over_hom (S : Scheme.{u}) :
    (relativeProjectiveLine S ↘ S) =
      pullback.fst (terminal.from S) (terminal.from (projectiveLine (ULift.{u} ℤ))) := rfl

end DCAG.Chow

end
