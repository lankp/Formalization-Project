/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/TransportEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.ConjugateNaturality

/-!
# Changes of the right adjoint and composition of adjunctions
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Adjunction

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C₀ : Type u₀} [Category.{v₀} C₀] {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]

/-- Two adjunctions of the same functors are equal if their units agree at every object. -/
private theorem ext_of_unit_app {F : C₀ ⥤ C₁} {G : C₁ ⥤ C₀} {a b : F ⊣ G}
    (h : ∀ X, a.unit.app X = b.unit.app X) : a = b :=
  Adjunction.ext (NatTrans.ext (funext h))

/-- Two successive retypings of the right adjoint are the retyping along the composite. -/
theorem ofNatIsoRight_trans {F : C₀ ⥤ C₁} {G G' G'' : C₁ ⥤ C₀} (a : F ⊣ G)
    (i : G ≅ G') (i' : G' ≅ G'') :
    (a.ofNatIsoRight i).ofNatIsoRight i' = a.ofNatIsoRight (i ≪≫ i') := by
  refine ext_of_unit_app fun X ↦ ?_
  simp [Adjunction.ofNatIsoRight]

/-- Retyping the right adjoint of the first factor of a composite of adjunctions. -/
theorem comp_ofNatIsoRight_left {F : C₀ ⥤ C₁} {G G' : C₁ ⥤ C₀} {H : C₁ ⥤ C₂} {I : C₂ ⥤ C₁}
    (a : F ⊣ G) (b : H ⊣ I) (j : G ≅ G') :
    (a.ofNatIsoRight j).comp b = (a.comp b).ofNatIsoRight (Functor.isoWhiskerLeft I j) := by
  refine ext_of_unit_app fun X ↦ ?_
  simp [comp_unit_app, Adjunction.ofNatIsoRight]

/-- Retyping the right adjoint of the second factor of a composite of adjunctions. -/
theorem comp_ofNatIsoRight_right {F : C₀ ⥤ C₁} {G : C₁ ⥤ C₀} {H : C₁ ⥤ C₂} {I I' : C₂ ⥤ C₁}
    (a : F ⊣ G) (b : H ⊣ I) (i : I ≅ I') :
    a.comp (b.ofNatIsoRight i) = (a.comp b).ofNatIsoRight (Functor.isoWhiskerRight i G) := by
  refine ext_of_unit_app fun X ↦ ?_
  simp [comp_unit_app, Adjunction.ofNatIsoRight]

end CategoryTheory.Adjunction

end
