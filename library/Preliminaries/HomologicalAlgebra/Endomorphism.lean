/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Endomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Endomorphism rings under fully faithful functors

A fully faithful functor `F` induces an isomorphism `End X ≃ End (F.obj X)`. Mathlib records
the multiplicative version `CategoryTheory.Functor.FullyFaithful.mulEquivEnd`; this file upgrades
it to a ring isomorphism (for additive functors between preadditive categories) and to an
`R`-algebra isomorphism (for `R`-linear functors between `R`-linear categories).
-/

@[expose] public section

namespace CategoryTheory.Functor.FullyFaithful

open CategoryTheory.Linear

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive C] [Preadditive D] {F : C ⥤ D} [F.Additive] (hF : F.FullyFaithful) (X : C)

/-- `mulEquivEnd` as an isomorphism between endomorphism rings. -/
@[simps!]
noncomputable def ringEquivEnd : End X ≃+* End (F.obj X) where
  __ := hF.mulEquivEnd X
  map_add' _ _ := by ext; simp [mulEquivEnd]

end CategoryTheory.Functor.FullyFaithful
