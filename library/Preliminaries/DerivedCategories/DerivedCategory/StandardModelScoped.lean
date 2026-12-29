/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/StandardModelScoped.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The standard model of the derived category, as a scoped instance

Opening the scope `DCAG.StandardDerivedModel` makes `HasDerivedCategory.standard C` the
derived category of every abelian category `C`, above the locally small models of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean` where a file also activates
those.
Under this scope the instance terms of
the different spellings of one category of modules (`X.Modules`,
`SheafOfModules (structureSheafRing X.toRingedSpace)`, `OXMod X.toRingedSpace`) share one head
and are compared argument by argument.

## Main definitions

* `DCAG.StandardDerivedModel.hasDerivedCategory`: the scoped instance.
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
