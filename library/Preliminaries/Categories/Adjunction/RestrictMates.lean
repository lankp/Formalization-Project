/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/RestrictMates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Restricting adjunctions along a pair of functors preserves adjoint mates

Let `iC : C ⥤ C'` and `iD : D ⥤ D'` be functors, and let two adjunctions `L₁' ⊣ R₁'` and
`L₂' ⊣ R₂'` between `C'` and `D'` be accompanied by adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂`
between `C` and `D` together with commutation isomorphisms `iC ⋙ Lᵢ' ≅ Lᵢ ⋙ iD` and
`iD ⋙ Rᵢ' ≅ Rᵢ ⋙ iC` through which the counits correspond. A transformation `α : L₂' ⟶ L₁'`
compatible with a transformation `β : L₂ ⟶ L₁` then has an adjoint mate compatible with the
adjoint mate of `β`.

The counit correspondence is the only property of the smaller adjunctions that is used, and it
holds for `CategoryTheory.Adjunction.restrictFullyFaithful` and for a composite of two
adjunctions each of which has it. Those two facts together cover the composite of two
restricted adjunctions, which is not itself a restricted adjunction on the nose.

## Main results

* `CategoryTheory.counit_comm_restrictFullyFaithful`: the counit correspondence holds for an
  adjunction restricted along fully faithful functors;

## Implementation notes

The proof of `CategoryTheory.conjugateEquiv_of_counit_comm_app` transposes along the second
ambient adjunction, where the statement becomes an equality of morphisms out of
`L₂'.obj (R₁'.obj (iD.obj Y))`, and then rewrites with the counit correspondence at both
indices. What is left is the naturality of `α` and the compatibility hypothesis.

Only the case of equal vertical functors is treated, which is the case in which mates are
transported by `CategoryTheory.conjugateEquiv`. The variant for a general 2-square, in which
the two adjunctions live between two different pairs of categories and six commutation
isomorphisms appear instead of four, is
`CategoryTheory.mateEquiv_restrictFullyFaithful_app` in
`SchemeTheory.ProEtaleCohomology.ProEtale.Cohomology.MateCoherence`; it is stated for
`CategoryTheory.Adjunction.restrictFullyFaithful` itself rather than for the counit
correspondence, so it does not apply to a composite of restricted adjunctions.

Nothing here carries a Stacks attribute: these are general facts about adjunctions and the
source states none of them.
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

/-- **The counit correspondence holds for a restricted adjunction.** The counit of
`CategoryTheory.Adjunction.restrictFullyFaithful`, read through `iD`, is the counit of the
ambient adjunction conjugated by the two commutation isomorphisms. -/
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
