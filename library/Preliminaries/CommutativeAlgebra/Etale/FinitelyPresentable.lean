/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/FinitelyPresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.RingTheory.Etale.Basic

/-!
# Étale algebras are finitely presentable objects

## Main results

* `CommAlgCat.isFinitelyPresentable_of_etale`: an étale `R`-algebra is a finitely presentable object
  of `CommAlgCat R`.
-/

@[expose] public section

open CategoryTheory

universe u

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace CommAlgCat

/-- Étale algebras are finitely presentable objects of `CommAlgCat R`. -/
theorem isFinitelyPresentable_of_etale {R : Type u} [CommRing R] (A : CommAlgCat.{u} R)
    [Algebra.Etale R A] : IsFinitelyPresentable.{u} A := by
  rw [IsFinitelyPresentable, ← isCardinalPresentable_iff_of_isEquivalence A _
    (commAlgCatEquivUnder (CommRingCat.of R)).functor]
  exact CommRingCat.isFinitelyPresentable_under (CommRingCat.of R) _
    ((RingHom.finitePresentation_algebraMap (A := R) (B := A)).mpr inferInstance)

end CommAlgCat
