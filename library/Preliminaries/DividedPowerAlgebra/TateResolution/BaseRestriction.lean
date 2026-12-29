/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/BaseRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.OneVariableLift
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.DirectLimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence

/-! # Reading a graded divided power algebra over a smaller base ring

A graded divided power algebra over `R` is one over any ring `R'` mapping to `R`: the grading,
strict graded commutativity and the divided powers depend on the coefficient ring only through
the underlying submodules, which is the content of
`library/Preliminaries/DividedPowerAlgebra/TateResolution/ScalarRestriction.lean`. This file bundles
that restriction as a `DividedPowers.TateResolution.GradedDPAlgebra` over the smaller base, so
that an algebra over `R` can be the *target* of a morphism out of a construction over `R'`.

This is the situation of the square-zero lift of Tag 09PS. The lift `π : B → A` goes from an
algebra over the square-zero extension `R'` to an algebra over the quotient `R`, and it is a
`RingHom`, not an `R`-algebra map; reading `A` over `R'` through `q` makes it an `R'`-algebra
map, which is the form the universal property of the construction of `B` produces.

## Implementation notes

The `R'`-algebra structure on the carrier is `Algebra.compHom`, and the `R'`-algebra structure on
`R` itself is `RingHom.toAlgebra`; `IsScalarTower R' R A` then holds because both reduce to
multiplying by the image of `q`. None of the three is declared as an instance — `q` is not
canonical — so each is introduced with a local `let` where it is needed, and every lemma below is
stated for the bundled algebra, whose fields carry the instances.

## References

* [Stacks Project, Tag 09PG](https://stacks.math.columbia.edu/tag/09PG)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

section BaseRestriction

variable {R' : Type u} {R : Type v} {A : Type w}
  [CommRing R'] [CommRing R] [Ring A] [Algebra R A]

/-- Along a ring map `q : R' → R`, scalar multiplication through `R` and scalar multiplication
through `q` agree: both are multiplication by the image of `q`. -/
public theorem isScalarTower_of_ringHom (q : R' →+* R) :
    letI : Algebra R' R := q.toAlgebra
    letI : Algebra R' A := Algebra.compHom A q
    IsScalarTower R' R A := by
  let _ : Algebra R' R := q.toAlgebra
  let _ : Algebra R' A := Algebra.compHom A q
  refine ⟨fun r' r a => ?_⟩
  have hsmul : ∀ (s : R') (x : A), s • x = algebraMap R A (q s) * x := fun s x => by
    rw [Algebra.smul_def]
    rfl
  have hbase : r' • r = q r' * r := rfl
  rw [hsmul, hbase, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]

end BaseRestriction

end DividedPowers.TateResolution

end
