/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/TransportBifunctorComparisonCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Functor.TransportBifunctorComparison
public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.Categories.Shift.CommShiftTwoPrecompIso
public import Preliminaries.Categories.Shift.CommShiftTwoDataTransport
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso

/-!
# A transported comparison of bifunctors commutes with the shift

In the setting of `CategoryTheory.Functor.transportBifunctorComparison`, let all categories carry
shifts by `A` and all functors and isomorphisms be compatible with them, in the first variable of
the bifunctors. If the comparison `δs : L_s(T_s(K, L)) ⟶ T'_s(L_s K, L_s L)` commutes with the
shift in `K`, and a natural comparison `δl` agrees with the transport of `δs` at all images under
an essentially surjective `G_C`, then `δl` commutes with the shift in `K` too, at every fixed
second argument.

## Main definitions

* `CategoryTheory.Functor.bifunctorComparisonFlip`: a comparison of bifunctors at a fixed second
  argument, as a morphism of functors of the first.

## Main results

* `CategoryTheory.Functor.commShift_bifunctorComparisonFlip_of_iso`: its shift compatibility only
  depends on the second argument up to isomorphism.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Functor

variable {Cs Cl Ds Dl : Type*} [Category Cs] [Category Cl] [Category Ds] [Category Dl]
  {A : Type*} [AddMonoid A] [HasShift Cs A] [HasShift Cl A] [HasShift Ds A] [HasShift Dl A]
  (GC : Cs ⥤ Cl) (GD : Ds ⥤ Dl) {Ts : Cs ⥤ Cs ⥤ Cs} {Tl : Cl ⥤ Cl ⥤ Cl}
  {Ts' : Ds ⥤ Ds ⥤ Ds} {Tl' : Dl ⥤ Dl ⥤ Dl} {Ls : Cs ⥤ Ds} {Ll : Cl ⥤ Dl}
  (pb : Ls ⋙ GD ≅ GC ⋙ Ll)
  (τC : GC ⋙ Tl ⋙ (whiskeringLeft _ _ _).obj GC ≅ Ts ⋙ (whiskeringRight _ _ _).obj GC)
  (τD : GD ⋙ Tl' ⋙ (whiskeringLeft _ _ _).obj GD ≅ Ts' ⋙ (whiskeringRight _ _ _).obj GD)
  (δs : uncurry.obj Ts ⋙ Ls ⟶ Ls.prod Ls ⋙ uncurry.obj Ts')
  [GC.CommShift A] [GD.CommShift A] [Ls.CommShift A] [Ll.CommShift A]
  [∀ L, (Ts.flip.obj L).CommShift A] [∀ L, (Tl.flip.obj L).CommShift A]
  [∀ L, (Ts'.flip.obj L).CommShift A] [∀ L, (Tl'.flip.obj L).CommShift A]

/-- The comparison `δs` at a fixed second argument `L`, as a morphism of functors of the first
argument. -/
@[simps]
def bifunctorComparisonFlip (L : Cs) : Ts.flip.obj L ⋙ Ls ⟶ Ls ⋙ Ts'.flip.obj (Ls.obj L) where
  app K := δs.app (K, L)
  naturality {K K'} u := by
    have := δs.naturality (u ×ₘ 𝟙 L)
    simpa using this

/-- A first-variable comparison at `L` commutes with the shift if it is conjugate, by the images
of an isomorphism `L ≅ L'`, to one at `L'` which does. -/
private theorem commShift_flip_of_conj {C D : Type*} [Category C] [Category D] [HasShift C A]
    [HasShift D A] {F : C ⥤ D} [F.CommShift A] {T : C ⥤ C ⥤ C} {T' : D ⥤ D ⥤ D}
    [∀ L, (T.flip.obj L).CommShift A] [∀ L, (T'.flip.obj L).CommShift A]
    [∀ {L L' : C} (g : L ⟶ L'), NatTrans.CommShift (T.flip.map g) A]
    [∀ {L L' : D} (g : L ⟶ L'), NatTrans.CommShift (T'.flip.map g) A] {L L' : C} (e : L ≅ L')
    (σ : T.flip.obj L ⋙ F ⟶ F ⋙ T'.flip.obj (F.obj L))
    (σ' : T.flip.obj L' ⋙ F ⟶ F ⋙ T'.flip.obj (F.obj L')) [NatTrans.CommShift σ' A]
    (h : ∀ K, σ.app K =
      F.map ((T.obj K).map e.hom) ≫ σ'.app K ≫ (T'.obj (F.obj K)).map (F.map e.inv)) :
    NatTrans.CommShift σ A := by
  have : NatTrans.CommShift (isoWhiskerRight (T.flip.mapIso e) F).hom A :=
    inferInstanceAs (NatTrans.CommShift (whiskerRight (T.flip.map e.hom) F) A)
  have : NatTrans.CommShift (isoWhiskerLeft F (T'.flip.mapIso (F.mapIso e))).hom A :=
    inferInstanceAs (NatTrans.CommShift (whiskerLeft F (T'.flip.map (F.map e.hom))) A)
  exact NatTrans.commShift_of_eq_conj (isoWhiskerRight (T.flip.mapIso e) F)
    (isoWhiskerLeft F (T'.flip.mapIso (F.mapIso e))) σ' (by ext K; exact h K)

/-- **The first-variable component of a comparison of bifunctors only depends on the fixed second
argument up to isomorphism**: the components at isomorphic objects are conjugate by the images of
the isomorphism under the two bifunctors, which commute with the shift. -/
theorem commShift_bifunctorComparisonFlip_of_iso
    [∀ {L L' : Cs} (g : L ⟶ L'), NatTrans.CommShift (Ts.flip.map g) A]
    [∀ {L L' : Ds} (g : L ⟶ L'), NatTrans.CommShift (Ts'.flip.map g) A] {L L' : Cs} (e : L ≅ L')
    (h : NatTrans.CommShift (bifunctorComparisonFlip δs L') A) :
    NatTrans.CommShift (bifunctorComparisonFlip δs L) A := by
  refine commShift_flip_of_conj e _ (bifunctorComparisonFlip δs L') (fun K => ?_)
  have := δs.naturality (𝟙 K ×ₘ e.hom)
  simp only [Functor.comp_map, uncurry_obj_map, Functor.map_id, NatTrans.id_app,
    Category.id_comp, Functor.prod_map] at this
  change δs.app (K, L) = Ls.map ((Ts.obj K).map e.hom) ≫ δs.app (K, L') ≫
    (Ts'.obj (Ls.obj K)).map (Ls.map e.inv)
  rw [reassoc_of% this]
  simp only [Functor.prod_obj, Functor.map_id, NatTrans.id_app]
  rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Functor.map_id]
  simp

end CategoryTheory.Functor

end
