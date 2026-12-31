/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EndActionLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# The map of endomorphism rings of an additive functor
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w r u₁ v₁ u₂ v₂ u₃ v₃

namespace DCAG.ModuleCatLift

/-- The ring homomorphism `End(Z) ⟶ End(H(Z))` of an additive functor `H`. -/
def mapEndRingHom {D₁ : Type u₁} [Category.{v₁} D₁] [Preadditive D₁] {D₂ : Type u₂}
    [Category.{v₂} D₂] [Preadditive D₂] (H : D₁ ⥤ D₂) [H.Additive] (Z : D₁) :
    End Z →+* End (H.obj Z) where
  toFun e := .of (H.map e.asHom)
  map_one' := End.ext (H.map_id Z)
  map_mul' _ _ := End.ext (H.map_comp _ _)
  map_zero' := End.ext (H.map_zero Z Z)
  map_add' _ _ := End.ext H.map_add

end DCAG.ModuleCatLift
