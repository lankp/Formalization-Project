/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/ExteriorPowerFiniteFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk

/-!
# Exterior powers of finite free modules

Let `(C, O)` be a ringed site. An exterior power of a finite free `O`-module is finite free. So the
terms of a Koszul complex are direct summands of finite free modules.

## Main results

* `AlgebraicGeometry.RingedSite.isFiniteFreeSummand_exteriorPower`
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {F : SheafOfModules.{u} (CategoryTheory.Sheaf.toRingCat X.J X.O)}

/-- An exterior power of a finite free module is a direct summand of a finite free module. -/
theorem isFiniteFreeSummand_exteriorPower
    (A : SheafOfModules.TensorExteriorSymmetricAlgebras X.J F)
    (ι : Type u) [Finite ι]
    (e : F ≅ SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat X.J X.O) ι) (n : ℕ) :
    IsFiniteFreeSummand X (A.exteriorPower n) := by
  obtain ⟨K, _, ⟨f⟩⟩ :=
    DCAG.SheafOfModules.exists_finite_nonempty_iso_free_exteriorPower X.J n A ι e
  exact isFiniteFreeSummand_of_retract_free X K (Retract.ofIso f)

end AlgebraicGeometry.RingedSite

end
