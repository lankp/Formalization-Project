/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Different/Formula/SquarePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Defs

/-!
# Presentations with as many relations as variables

## Main results

* `Algebra.Presentation.isRelativeGlobalCompleteIntersection_of_card_eq`: such a presentation of a
  quasi-finite algebra is a relative global complete intersection.

## References

* [Stacks Project, Tag 00SP](https://stacks.math.columbia.edu/tag/00SP)
* [Stacks Project, Tag 0BWD](https://stacks.math.columbia.edu/tag/0BWD)
-/

@[expose] public section

universe u v

namespace Algebra.Presentation

/-- A presentation of a quasi-finite algebra with as many relations as variables is a relative
global complete intersection. -/
theorem isRelativeGlobalCompleteIntersection_of_card_eq {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] [Algebra.QuasiFinite A B] {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.Presentation A B ι σ) (hcard : Nat.card σ = Nat.card ι) :
    P.IsRelativeGlobalCompleteIntersection :=
  ⟨fun p _ _ ↦ by
    have : IsArtinianRing (p.Fiber B) := inferInstance
    rw [ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance]
    simp [hcard]⟩

end Algebra.Presentation
