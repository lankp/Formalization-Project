/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreePowerSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-!
# Direct sums of free sheaves of modules

## Main definitions

* `SheafOfModules.freeSigmaIso`: the direct sum of the free sheaves of modules on `K i` is free on
  the disjoint union of the `K i`.
-/

@[expose] public section

universe u v₁ u₁

open CategoryTheory Limits

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {O : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

section Sigma

variable {ι : Type u} (K : ι → Type u)

/-- The direct sum of the free sheaves of modules on `K i` is free on the disjoint union of the `K
i`. -/
noncomputable def freeSigmaIso [HasCoproduct fun i ↦ free (R := O) (K i)] :
    (∐ fun i ↦ free (R := O) (K i)) ≅ free (R := O) (Σ i, K i) :=
  sigmaSigmaIso K fun _ (_ : K _) ↦ unit O

end Sigma

end SheafOfModules

end
