/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/RestrictMates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# The counit of a restricted adjunction
-/

@[expose] public section

namespace CategoryTheory

open Category

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

section Restrict

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
  {iC : C ⥤ C'} {iD : D ⥤ D'}
  {L' : C' ⥤ D'} {R' : D' ⥤ C'} {L : C ⥤ D} {R : D ⥤ C}

/-- The counit of `CategoryTheory.Adjunction.restrictFullyFaithful`, read through `iD`, is the
counit of the ambient adjunction conjugated by the two commutation isomorphisms. -/
theorem counit_comm_restrictFullyFaithful (adj : L' ⊣ R') (hiC : iC.FullyFaithful)
    (hiD : iD.FullyFaithful) (c : iC ⋙ L' ≅ L ⋙ iD) (d : iD ⋙ R' ≅ R ⋙ iC) (Y : D) :
    c.hom.app (R.obj Y) ≫
        iD.map ((adj.restrictFullyFaithful hiC hiD c d).counit.app Y) =
      L'.map (d.inv.app Y) ≫ adj.counit.app (iD.obj Y) := by
  rw [Adjunction.map_restrictFullyFaithful_counit_app]
  simp

end Restrict

end CategoryTheory

end
