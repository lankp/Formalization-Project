/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerBridgeSuccIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge

/-!
# The step maps of the two integer tensor powers agree

There are two developments of the integer tensor power `L^{⊗ n}` of an invertible sheaf of
modules on a ringed site: `DCAG.SheafOfModules.Invertible.tensorPower` assumes
`AlgebraicGeometry.SheafOfModules.IsInvertible`, while
`DCAG.SheafOfModules.TensorPower.tensorPower` assumes that tensoring on the right by `L` is an
equivalence, and the two powers are the same sheaf of modules
(`DCAG.SheafOfModules.Invertible.tensorPower_eq_tensorPower`). Each development builds its step
map `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}` from its own copy of the successor comparison for integer
iterates of an autoequivalence, `DCAG.SheafOfModules.Invertible.powSuccIso` and
`DCAG.Equivalence.powSuccIso`. This file proves that the two copies agree, and hence that the
two step maps agree.

## Main results

* `DCAG.SheafOfModules.Invertible.powNatSuccIso_eq`,
  `DCAG.SheafOfModules.Invertible.powNatInverseSuccIso_eq` and
  `DCAG.SheafOfModules.Invertible.powSuccIso_eq`: the two copies of the successor comparison
  for iterates of an autoequivalence are the same isomorphism, for non-negative iterates, for
  inverse iterates, and for integer iterates respectively.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace DCAG.SheafOfModules.Invertible

section Iterates

variable {A : Type u} [Category.{v} A]

/-- The two copies of the successor comparison for non-negative iterates of an autoequivalence
are the same isomorphism. -/
theorem powNatSuccIso_eq (e : A ≌ A) :
    (n : ℕ) → (M : A) → powNatSuccIso e n M = DCAG.Equivalence.powNatSuccIso e n M
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, M => powNatSuccIso_eq e (n + 1) (e.functor.obj M)

end Iterates

end DCAG.SheafOfModules.Invertible

end
