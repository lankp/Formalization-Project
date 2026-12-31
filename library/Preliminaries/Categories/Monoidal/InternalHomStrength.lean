/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InternalHomStrength.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The strength of an internal-hom adjunction
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- For an adjunction `- ⊗ M ⊣ H` in a monoidal category, the strength is the morphism
`K ⊗ H(L) ⟶ H(K ⊗ L)` adjoint to the associator followed by `K ⊗ -` of the counit. It is the
diagonal morphism of [Stacks, Tag 0BYS]. -/
noncomputable def internalHomStrength {M : C} {H : C ⥤ C} (a : tensorRight M ⊣ H) (K L : C) :
    K ⊗ H.obj L ⟶ H.obj (K ⊗ L) :=
  a.homEquiv _ _ ((α_ K (H.obj L) M).hom ≫ K ◁ a.counit.app L)

end CategoryTheory.MonoidalCategory

end
