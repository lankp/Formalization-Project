/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/EssentiallyConstant/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.EssentiallyConstant.ProObject

/-!
# Transporting essential constancy along functors and reindexings

Let `M : J ⥤ C` be essentially constant with respect to a cocone `t`, in the sense of
Stacks 05PU(1): there are an index `i` and a section `r : t.pt ⟶ M i` of the coprojection at
`i` through which every transition map of `M` eventually factors
(`EssentiallyConstantInd.IsEssentiallyConstantWith`). This file shows how such a witness moves
along the following operations, and dually for pro-objects:

* postcomposition with an arbitrary functor `G : C ⥤ C'` (the witness is `G.map r`);
* replacing the diagram by a naturally isomorphic one;
* restricting along a full and essentially surjective functor of index categories — in
  particular along an equivalence;
* restricting along a full functor `Φ : I ⥤ J` into a filtered category every object of which
  maps to an object of the image of `Φ`, and conversely extending a witness for `Φ ⋙ M` back
  to `M`.

The last pair is the cofinality argument of Stacks 05T5: for such a `Φ` a cocone on `M` is
essentially constant exactly when its restriction along `Φ` is.

The consequences for the predicates `IsEssentiallyConstantInd` / `IsEssentiallyConstantPro`
(the value quantified existentially) are recorded as well.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.EssentiallyConstantInd

variable {J : Type*} [Category J] {C : Type*} [Category C]
  {M : J ⥤ C} {t : Cocone M} {i : J} {r : t.pt ⟶ M.obj i}

namespace IsEssentiallyConstantWith

/-- Essential constancy is preserved by postcomposition with any functor (Stacks 05SH at the
level of witnesses): `G.map r` is a witness for `G.mapCocone t`. -/
theorem map (h : IsEssentiallyConstantWith M t i r) {C' : Type*} [Category C'] (G : C ⥤ C') :
    IsEssentiallyConstantWith (M ⋙ G) (G.mapCocone t) i (G.map r) where
  retraction := by simpa using congrArg G.map h.retraction
  cofinal j := by
    obtain ⟨k, σ, τ, hk⟩ := h.cofinal j
    exact ⟨k, σ, τ, by simp [hk]⟩

/-- Essential constancy is transported along a natural isomorphism of diagrams. -/
theorem precompose (h : IsEssentiallyConstantWith M t i r) {N : J ⥤ C} (α : N ≅ M) :
    IsEssentiallyConstantWith N ((Cocone.precompose α.hom).obj t) i (r ≫ α.inv.app i) where
  retraction := by simp [h.retraction]
  cofinal j := by
    obtain ⟨k, σ, τ, hk⟩ := h.cofinal j
    refine ⟨k, σ, τ, ?_⟩
    have hN : ∀ {a b : J} (f : a ⟶ b), N.map f = α.hom.app a ≫ M.map f ≫ α.inv.app b := by
      intro a b f
      rw [← Category.assoc, ← α.hom.naturality, Category.assoc, Iso.hom_inv_id_app,
        Category.comp_id]
    rw [hN τ, hN σ]
    simp [hk]

/-- Essential constancy is inherited by the restriction along a full and essentially surjective
functor of index categories, e.g. along an equivalence. -/
theorem whisker_of_essSurj (h : IsEssentiallyConstantWith M t i r)
    {J' : Type*} [Category J'] (e : J' ⥤ J) [e.Full] [e.EssSurj] :
    IsEssentiallyConstantWith (e ⋙ M) (t.whisker e) (e.objPreimage i)
      (r ≫ M.map (e.objObjPreimageIso i).inv) where
  retraction := by simp [h.retraction]
  cofinal j := by
    obtain ⟨k, σ, τ, hk⟩ := h.cofinal (e.obj j)
    refine ⟨e.objPreimage k, e.preimage ((e.objObjPreimageIso i).hom ≫ σ ≫
      (e.objObjPreimageIso k).inv), e.preimage (τ ≫ (e.objObjPreimageIso k).inv), ?_⟩
    simp [hk]

end IsEssentiallyConstantWith

/-- The predicate `IsEssentiallyConstantInd` is invariant under reindexing along an equivalence,
postcomposition with a functor and natural isomorphism of diagrams. -/
theorem IsEssentiallyConstantInd.of_equivalence {M : J ⥤ C} (h : IsEssentiallyConstantInd M)
    {J' : Type*} [Category J'] {C' : Type*} [Category C'] {N : J' ⥤ C'} (e : J' ⥤ J)
    [e.IsEquivalence] (G : C ⥤ C') (α : N ≅ e ⋙ M ⋙ G) : IsEssentiallyConstantInd N := by
  obtain ⟨t, i, r, h⟩ := h
  exact ⟨_, _, _, ((h.map G).whisker_of_essSurj e).precompose α⟩

/-- Transport of an essentially constant ind-object with an invertible coprojection at a
distinguished index, along an equivalence `e` of index categories, a functor `G` of targets and a
natural isomorphism `α`: the transported cocone has an invertible coprojection at any index `j₀`
with `e.obj j₀ ≅ i₀`. -/
theorem exists_isIso_of_equivalence {M : J ⥤ C} {J' : Type*} [Category J'] {C' : Type*}
    [Category C'] {N : J' ⥤ C'} (e : J' ⥤ J) [e.IsEquivalence] (G : C ⥤ C')
    (α : N ≅ e ⋙ M ⋙ G) {j₀ : J'} {i₀ : J} (φ : e.obj j₀ ≅ i₀)
    (h : ∃ c : Cocone M, (∃ i r, IsEssentiallyConstantWith M c i r) ∧ IsIso (c.ι.app i₀)) :
    ∃ c : Cocone N, (∃ i r, IsEssentiallyConstantWith N c i r) ∧ IsIso (c.ι.app j₀) := by
  obtain ⟨c, ⟨i, r, hc⟩, hi⟩ := h
  refine ⟨_, ⟨_, _, ((hc.map G).whisker_of_essSurj e).precompose α⟩, ?_⟩
  have h₁ : c.ι.app (e.obj j₀) = M.map φ.hom ≫ c.ι.app i₀ := (c.w φ.hom).symm
  simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, Cocone.whisker_ι,
    Functor.whiskerLeft_app, Functor.mapCocone_ι_app, h₁, G.map_comp]
  infer_instance

/-- For a filtered index category, a cocone that the covariant Hom functors `Mor(W, -)` all send to
colimit cocones carries an essential-constancy witness (Stacks 05PY, (2) ⇒ (1)); no smallness of
the index category is needed. -/
theorem exists_isEssentiallyConstantWith_of_isColimit_coyoneda [IsFiltered J] {M : J ⥤ C}
    (c : Cocone M)
    (hc : ∀ W : C, Nonempty (IsColimit ((coyoneda.obj (Opposite.op W)).mapCocone c))) :
    ∃ i r, IsEssentiallyConstantWith M c i r := by
  obtain ⟨j, r, hr⟩ := Types.jointly_surjective_of_isColimit (hc c.pt).some (𝟙 c.pt)
  dsimp at hr
  refine ⟨j, r, hr, fun i => ?_⟩
  have h : ((coyoneda.obj (Opposite.op (M.obj i))).mapCocone c).ι.app i (𝟙 _) =
      ((coyoneda.obj (Opposite.op (M.obj i))).mapCocone c).ι.app j (c.ι.app i ≫ r) := by
    dsimp
    rw [Category.id_comp, Category.assoc, hr, Category.comp_id]
  obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (hc (M.obj i)).some).1 h
  exact ⟨k, g, f, by simpa using hfg⟩

end CategoryTheory.EssentiallyConstantInd
