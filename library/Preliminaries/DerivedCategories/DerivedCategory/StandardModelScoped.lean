/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/StandardModelScoped.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The standard derived category as a scoped instance

## Main definitions

* `DCAG.StandardDerivedModel.hasDerivedCategory`: the standard derived category of an abelian
  category, preferred to all others where the scope `DCAG.StandardDerivedModel` is open.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.StandardDerivedModel

/-- The standard model of the derived category of an abelian category, as a scoped instance. -/
scoped instance (priority := 1100) hasDerivedCategory (C : Type*) [Category* C] [Abelian C] :
    HasDerivedCategory C :=
  HasDerivedCategory.standard C

end DCAG.StandardDerivedModel

end
