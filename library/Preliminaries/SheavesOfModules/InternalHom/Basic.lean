/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InternalHom/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Mathlib.CategoryTheory.Abelian.Subobject

/-!
# The internal Hom of presheaves of modules

## Main definitions

* `DCAG.InternalHom.monoidalClosedOfGrothendieckAbelian`: a Grothendieck abelian monoidal category
  is closed if tensoring on the left preserves colimits.

## Main results

* `DCAG.InternalHom.instMonoidalClosed`: the category of presheaves of modules over a presheaf of
  commutative rings on a small category is closed.
-/

@[expose] public section

universe w v u

open CategoryTheory Category Limits MonoidalCategory Opposite

namespace DCAG.InternalHom

section GrothendieckAbelian

variable (D : Type u) [Category.{v} D] [Abelian D] [IsGrothendieckAbelian.{w} D]
  [MonoidalCategory D] [∀ M : D, PreservesColimitsOfSize.{w, w} (tensorLeft M)]

/-- A Grothendieck abelian monoidal category is closed if tensoring on the left preserves colimits.
-/
@[instance_reducible]
noncomputable def monoidalClosedOfGrothendieckAbelian : MonoidalClosed D :=
  MonoidalClosed.mk fun M ↦
    have : (tensorLeft M).IsLeftAdjoint :=
      isLeftAdjoint_of_preservesColimits_of_isSeparating.{w} (isSeparator_separator D) _
    Closed.mk _ (Adjunction.ofIsLeftAdjoint (tensorLeft M))

end GrothendieckAbelian

section PresheafOfModules

variable {C : Type u} [SmallCategory C] (R : Cᵒᵖ ⥤ CommRingCat.{u})

/-- The category of presheaves of modules over a presheaf of commutative rings on a small category
is closed. -/
noncomputable instance instMonoidalClosed :
    MonoidalClosed (PresheafOfModulesOfCommRing.{u} R) :=
  monoidalClosedOfGrothendieckAbelian.{u} _

end PresheafOfModules

end DCAG.InternalHom

end
