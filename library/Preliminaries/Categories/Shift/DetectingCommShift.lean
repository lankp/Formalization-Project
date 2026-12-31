/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/DetectingCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Detecting the commutation of a natural transformation with the shift

A natural transformation of functors that commute with a shift commutes with it,
`CategoryTheory.NatTrans.CommShift`, if it does so after precomposition with an essentially
surjective functor, after whiskering with a faithful functor, or up to isomorphisms that commute
with the shift. -/

@[expose] public section

universe v u v' u' v'' u''

namespace CategoryTheory.NatTrans

/-- Two natural transformations are equal if they agree on the image of an essentially surjective
functor. -/
theorem ext_of_essSurj {V : Type u} [Category.{v} V] {H : Type u'} [Category.{v'} H]
    {E : Type u''} [Category.{v''} E] (q : V ⥤ H) [q.EssSurj] {F G : H ⥤ E} {τ τ' : F ⟶ G}
    (h : ∀ X : V, τ.app (q.obj X) = τ'.app (q.obj X)) : τ = τ' := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  rw [← cancel_epi (F.map (q.objObjPreimageIso Y).hom), τ.naturality, τ'.naturality, h]

/-- A transformation commutes with the shift if its restriction along an essentially surjective
functor does. -/
theorem commShift_of_whiskerLeft {V : Type u} [Category.{v} V] {H : Type u'} [Category.{v'} H]
    {E : Type u''} [Category.{v''} E] {M : Type*} [AddMonoid M]
    [HasShift V M] [HasShift H M] [HasShift E M]
    (q : V ⥤ H) [q.EssSurj] [q.CommShift M]
    {F G : H ⥤ E} [F.CommShift M] [G.CommShift M] (η : F ⟶ G)
    (h : NatTrans.CommShift (Functor.whiskerLeft q η) M) :
    NatTrans.CommShift η M := by
  refine NatTrans.CommShift.of_core fun a ↦ ⟨ext_of_essSurj q fun X ↦ ?_⟩
  have hc := NatTrans.shift_app_comm (Functor.whiskerLeft q η) a X
  have hn := η.naturality ((q.commShiftIso a).hom.app X)
  dsimp at hc hn ⊢
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at hc
  rw [← cancel_epi (F.map ((q.commShiftIso a).hom.app X)), ← Category.assoc, hc,
    ← Category.assoc, ← hn, Category.assoc]

/-- The conjugate of a transformation that commutes with the shift by isomorphisms that commute with
it commutes with the shift. -/
theorem commShift_of_eq_conj {H : Type u} [Category.{v} H] {E : Type u'} [Category.{v'} E]
    {M : Type*} [AddMonoid M] [HasShift H M] [HasShift E M]
    {F₁ F₂ G₁ G₂ : H ⥤ E} [F₁.CommShift M] [F₂.CommShift M] [G₁.CommShift M] [G₂.CommShift M]
    (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) [NatTrans.CommShift eF.hom M] [NatTrans.CommShift eG.hom M]
    {η : F₁ ⟶ G₁} (θ : F₂ ⟶ G₂) [NatTrans.CommShift θ M]
    (h : η = eF.hom ≫ θ ≫ eG.inv) : NatTrans.CommShift η M := by
  subst h
  infer_instance

/-- A transformation equal to one that commutes with the shift commutes with it. -/
theorem commShift_of_eq {H : Type u} [Category.{v} H] {E : Type u'} [Category.{v'} E]
    {M : Type*} [AddMonoid M] [HasShift H M] [HasShift E M]
    {F G : H ⥤ E} [F.CommShift M] [G.CommShift M] {η θ : F ⟶ G}
    [NatTrans.CommShift θ M] (h : η = θ) : NatTrans.CommShift η M := by
  subst h
  infer_instance

end CategoryTheory.NatTrans

end
