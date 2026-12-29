/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/TransportEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.ConjugateNaturality

/-!
# Transporting adjunctions along equivalences, and the retypings that come with it

An adjunction `L ⊣ R` between two categories can be *conjugated* by equivalences of those
categories: composing with the adjunction of each equivalence gives an adjunction
`(d.inverse ⋙ L) ⋙ e.functor ⊣ e.inverse ⋙ (R ⋙ d.functor)`.  That is how a morphism of
topoi is transported along a comparison equivalence, and how the adjunctions on the small
étale topoi of an algebraic space are obtained from those on the spaces-étale topoi.

Working with such transports means constantly rewriting an adjunction along an isomorphism of
one of its two adjoints — `CategoryTheory.Adjunction.ofNatIsoLeft` and
`CategoryTheory.Adjunction.ofNatIsoRight` — and asking what those retypings do to the adjoint
mate.  This file collects the bookkeeping.

Two neighbouring facts are already in the draft and are not duplicated here: associativity of
`CategoryTheory.Adjunction.comp` is `CategoryTheory.Adjunction.comp_assoc` in
`StacksFrontier.CategoryTheory.Sites.Simplicial.TotalAugmentationForkInverseImage`, and the
effect of retyping the left adjoints on the mate bijection is
`DCAG.CategoryTheory.conjugateEquiv_ofNatIsoLeft` in
`Preliminaries.SitesAndSheaves.SemiRepresentable.PushPullNaturality`.

## Main results

* `CategoryTheory.Adjunction.ofNatIsoLeft_trans`,
  `CategoryTheory.Adjunction.ofNatIsoRight_trans`: two successive retypings are the retyping
  along the composite isomorphism.
* `CategoryTheory.Adjunction.comp_ofNatIsoLeft_left`,
  `CategoryTheory.Adjunction.comp_ofNatIsoLeft_right`,
  `CategoryTheory.Adjunction.comp_ofNatIsoRight_left`,
  `CategoryTheory.Adjunction.comp_ofNatIsoRight_right`: a retyping of one factor of a
  composite of adjunctions is a retyping of the composite along the whiskered isomorphism.

## Implementation notes

`CategoryTheory.conjugateEquiv_transport_comp_ofNatIsoLeft` has to move the three retypings
`CategoryTheory.Adjunction.ofNatIsoLeft` out of a mate.  The general statement that does this
is `DCAG.CategoryTheory.conjugateEquiv_ofNatIsoLeft`, which lives in a file about sites that
this one must not import, so the instance of it needed here is proved in place, by the same
`ext`-and-`simp` on the units and counits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Adjunction

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C₀ : Type u₀} [Category.{v₀} C₀] {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]

/-- Two adjunctions with the same adjoints are equal as soon as their units agree componentwise. -/
private theorem ext_of_unit_app {F : C₀ ⥤ C₁} {G : C₁ ⥤ C₀} {a b : F ⊣ G}
    (h : ∀ X, a.unit.app X = b.unit.app X) : a = b :=
  Adjunction.ext (NatTrans.ext (funext h))

/-- Two successive retypings of the right adjoint are the retyping along the composite. -/
theorem ofNatIsoRight_trans {F : C₀ ⥤ C₁} {G G' G'' : C₁ ⥤ C₀} (a : F ⊣ G)
    (i : G ≅ G') (i' : G' ≅ G'') :
    (a.ofNatIsoRight i).ofNatIsoRight i' = a.ofNatIsoRight (i ≪≫ i') := by
  refine ext_of_unit_app fun X => ?_
  simp [Adjunction.ofNatIsoRight]

/-- Retyping the right adjoint of the first factor of a composite of adjunctions. -/
theorem comp_ofNatIsoRight_left {F : C₀ ⥤ C₁} {G G' : C₁ ⥤ C₀} {H : C₁ ⥤ C₂} {I : C₂ ⥤ C₁}
    (a : F ⊣ G) (b : H ⊣ I) (j : G ≅ G') :
    (a.ofNatIsoRight j).comp b = (a.comp b).ofNatIsoRight (Functor.isoWhiskerLeft I j) := by
  refine ext_of_unit_app fun X => ?_
  simp [comp_unit_app, Adjunction.ofNatIsoRight]

/-- Retyping the right adjoint of the second factor of a composite of adjunctions. -/
theorem comp_ofNatIsoRight_right {F : C₀ ⥤ C₁} {G : C₁ ⥤ C₀} {H : C₁ ⥤ C₂} {I I' : C₂ ⥤ C₁}
    (a : F ⊣ G) (b : H ⊣ I) (i : I ≅ I') :
    a.comp (b.ofNatIsoRight i) = (a.comp b).ofNatIsoRight (Functor.isoWhiskerRight i G) := by
  refine ext_of_unit_app fun X => ?_
  simp [comp_unit_app, Adjunction.ofNatIsoRight]

end CategoryTheory.Adjunction

end
