/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFiniteFreeSummand/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Sheaves of modules that are locally a direct summand of a finite free module

## Main definitions

* `DCAG.SheafOfModules.IsLocallyFiniteFreeSummand`: every point has an open neighbourhood on which
  the module is a retract of a finite free module.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0FNW](https://stacks.math.columbia.edu/tag/0FNW)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace DCAG.SheafOfModules

universe u

/-- A sheaf of modules `F` on a ringed space is locally a direct summand of a finite free module if
every point has an open neighbourhood `U` on which `F` is a retract of `𝒪_U^{⊕ n}`, for some `n`
([Stacks Project, Tag 0FNV]). -/
def IsLocallyFiniteFreeSummand (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F : SheafOfModules.{u} (structureSheafRing X)) :
    Prop :=
  ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧ ∃ n : ℕ,
    Nonempty (Retract (F.over U)
      (SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n))))

end DCAG.SheafOfModules
