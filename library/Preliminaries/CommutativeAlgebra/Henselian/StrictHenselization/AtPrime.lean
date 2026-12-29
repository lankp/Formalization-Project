/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/StrictHenselization/AtPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The strict henselization of a ring at a prime

For a commutative ring `C` and a prime `p ⊆ C`, the *strict henselization of `C` at `p`* is a
strict henselization `C^sh_p` of the local ring `C_p`, regarded as a `C`-algebra through
`C → C_p → C^sh_p`. As a `C`-algebra it is a filtered colimit of étale `C`-algebras.

## Main results

* `DCAG.flat_of_indEtale`: an ind-étale algebra is flat, with the base and the algebra in
  independent universes.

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

end
