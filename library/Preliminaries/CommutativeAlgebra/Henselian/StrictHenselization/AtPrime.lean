/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/StrictHenselization/AtPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs

/-!
# The strict henselization of a ring at a prime

A strict henselization of `C_p` is, as a `C`-algebra, a filtered colimit of étale `C`-algebras.

## Main results

* `DCAG.flat_of_indEtale`: an ind-étale algebra is flat.

## References

* [Stacks Project, Tag 04GP](https://stacks.math.columbia.edu/tag/04GP)
* [Stacks Project, Tag 04GU](https://stacks.math.columbia.edu/tag/04GU)
* [Stacks Project, Tag 0BSI](https://stacks.math.columbia.edu/tag/0BSI)
* [Stacks Project, Tag 00QP](https://stacks.math.columbia.edu/tag/00QP)

## Tags

strict henselization, prime ideal, ind-étale, filtered colimit, étale neighbourhood
-/

@[expose] public section

open CategoryTheory IsLocalRing
open scoped TensorProduct

universe u v w

namespace DCAG

/-- An ind-étale algebra is flat. -/
theorem flat_of_indEtale {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (h : IndEtale A B) : Module.Flat A B :=
  have : Module.Flat A (ULift.{u} B) := CommAlgCat.flat_of_ind_etale h
  Module.Flat.of_linearEquiv (ULift.algEquiv : ULift.{u} B ≃ₐ[A] B).symm.toLinearEquiv

end DCAG
