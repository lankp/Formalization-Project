/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Serre duality and equivalences of linear categories

Let `C` be a `k`-linear category, `U` a full subcategory and `G : U ⥤ C` a functor such that
$\operatorname{Hom}(Q, G(P))$ is the dual of $\operatorname{Hom}(P, Q)$, naturally in `P` in `U` and
`Q` in `C`.  A `k`-linear equivalence `F` carries this duality along: if `H : V ⥤ D` has the same
property on the target and `F` maps `U` into `V`, then `F(G(P)) ≅ H(F(P))`, naturally in `P`.  The
dualities are given by linear forms on $\operatorname{Hom}(P, G(P))$, the traces.

## Main definitions

* `CategoryTheory.IsSerreTrace`: a family of linear forms which gives the duality.
* `CategoryTheory.IsSerreTrace.compareIso`: the isomorphism `F(G(P)) ≅ H(F(P))`.
-/

@[expose] public noncomputable section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ w

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- Let `G : U ⥤ C` be a functor on a full subcategory `U` of a `k`-linear category `C`.  A family
of linear forms $\tau_P \colon \operatorname{Hom}(P, G(P)) \to k$ is a **Serre trace** for `G` if
the pairings $\operatorname{Hom}(Q, G(P)) \times \operatorname{Hom}(P, Q) \to k$,
$(g, s) \mapsto \tau_P(g \circ s)$, identify $\operatorname{Hom}(Q, G(P))$ with the dual of
$\operatorname{Hom}(P, Q)$, and these isomorphisms are natural in `P`.  (They are natural in `Q` by
their form.) -/
structure IsSerreTrace {U : ObjectProperty C} (G : U.FullSubcategory ⥤ C)
    (τ : ∀ P : U.FullSubcategory, Module.Dual k (P.obj ⟶ G.obj P)) : Prop where
  /-- The pairing identifies $\operatorname{Hom}(Q, G(P))$ with the dual of
  $\operatorname{Hom}(P, Q)$. -/
  bijective (P : U.FullSubcategory) (Q : C) : Function.Bijective fun g : Q ⟶ G.obj P ↦
    (τ P ∘ₗ Linear.rightComp k P.obj g : Module.Dual k (P.obj ⟶ Q))
  /-- The pairing is natural in `P`. -/
  comp_map {P P' : U.FullSubcategory} (p : P ⟶ P') (h : P'.obj ⟶ G.obj P) :
    τ P' (h ≫ G.map p) = τ P (p.hom ≫ h)

namespace IsSerreTrace

variable {U : ObjectProperty C} {V : ObjectProperty D} {G : U.FullSubcategory ⥤ C}
  {H : V.FullSubcategory ⥤ D} {τ : ∀ P : U.FullSubcategory, Module.Dual k (P.obj ⟶ G.obj P)}
  {τ' : ∀ P : V.FullSubcategory, Module.Dual k (P.obj ⟶ H.obj P)}

/-- A morphism `g : Q ⟶ G(P)` is determined by the values $\tau_P(g \circ s)$. -/
theorem hom_ext (a : IsSerreTrace G τ) {P : U.FullSubcategory} {Q : C} {g g' : Q ⟶ G.obj P}
    (h : ∀ s : P.obj ⟶ Q, τ P (s ≫ g) = τ P (s ≫ g')) : g = g' :=
  (a.bijective P Q).1 (LinearMap.ext h)

/-- Every linear form on $\operatorname{Hom}(P, Q)$ is $s \mapsto \tau_P(g \circ s)$ for some
`g : Q ⟶ G(P)`. -/
theorem exists_hom (a : IsSerreTrace G τ) {P : U.FullSubcategory} {Q : C}
    (f : Module.Dual k (P.obj ⟶ Q)) : ∃ g : Q ⟶ G.obj P, ∀ s, τ P (s ≫ g) = f s :=
  (a.bijective P Q).2 f |>.imp fun _ hg ↦ LinearMap.congr_fun hg

variable (a : IsSerreTrace G τ) (b : IsSerreTrace H τ') {F : C ⥤ D} [F.Full] [F.Faithful]
  [F.Additive] [F.Linear k] (hF : U ≤ V.inverseImage F)

include b in
/-- For a fully faithful `k`-linear functor `F : C ⥤ D` there is a morphism
`c : F(G(P)) ⟶ H(F(P))` with $\tau'_{F(P)}(c \circ F(s)) = \tau_P(s)$. -/
theorem exists_compare (P : U.FullSubcategory) :
    ∃ c : F.obj (G.obj P) ⟶ H.obj ⟨F.obj P.obj, hF _ P.property⟩, ∀ s : P.obj ⟶ G.obj P,
      τ' ⟨F.obj P.obj, hF _ P.property⟩ (F.map s ≫ c) = τ P s := by
  let E := LinearEquiv.ofBijective (F.mapLinearMap k (X := P.obj) (Y := G.obj P))
    ⟨F.map_injective, F.map_surjective⟩
  obtain ⟨c, hc⟩ := b.exists_hom (P := ⟨F.obj P.obj, hF _ P.property⟩)
    (τ P ∘ₗ E.symm.toLinearMap)
  exact ⟨c, fun s ↦ (hc _).trans (congrArg (τ P) (E.symm_apply_apply s))⟩

/-- The canonical morphism `F(G(P)) ⟶ H(F(P))`. -/
def compare (P : U.FullSubcategory) : F.obj (G.obj P) ⟶ H.obj ⟨F.obj P.obj, hF _ P.property⟩ :=
  (exists_compare (τ := τ) b hF P).choose

/-- Let `F` be a fully faithful `k`-linear functor which maps `U` into `V`, let `τ` be a family of
linear forms on the groups $\operatorname{Hom}(P, G(P))$ and let `τ'` be a Serre trace for the
functor `H` on `V`. The canonical morphism `c : F(G(P)) ⟶ H(F(P))` satisfies
$\tau'_{F(P)}(c \circ F(s)) = \tau_P(s)$ for every `s : P ⟶ G(P)`. -/
@[simp]
theorem map_comp_compare (P : U.FullSubcategory) (s : P.obj ⟶ G.obj P) :
    τ' ⟨F.obj P.obj, hF _ P.property⟩ (F.map s ≫ compare (τ := τ) b hF P) = τ P s :=
  (exists_compare (τ := τ) b hF P).choose_spec s

include a in
/-- The canonical morphism `F(G(P)) ⟶ H(F(P))` is an isomorphism if `F` is an equivalence. -/
theorem isIso_compare [F.EssSurj] (P : U.FullSubcategory) :
    IsIso (compare (τ := τ) b hF P) := by
  let P' : V.FullSubcategory := ⟨F.obj P.obj, hF _ P.property⟩
  refine isIso_of_yoneda_map_bijective _ fun T ↦ ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · let e := F.objObjPreimageIso T
    refine (cancel_epi e.hom).1 ?_
    obtain ⟨x', hx⟩ := F.map_surjective (e.hom ≫ x)
    obtain ⟨y', hy⟩ := F.map_surjective (e.hom ≫ y)
    rw [← hx, ← hy]
    refine congrArg F.map (a.hom_ext fun s ↦ ?_)
    rw [← map_comp_compare b hF P, ← map_comp_compare b hF P, F.map_comp, F.map_comp, hx, hy]
    simpa using congrArg (fun t ↦ τ' P' (F.map s ≫ e.hom ≫ t)) h
  · let e := F.objObjPreimageIso T
    obtain ⟨g, hg⟩ := a.exists_hom (P := P) (τ' P' ∘ₗ Linear.rightComp k _ (e.hom ≫ y) ∘ₗ
      F.mapLinearMap k)
    refine ⟨e.inv ≫ F.map g, (cancel_epi e.hom).1 (b.hom_ext (P := P') fun s ↦ ?_)⟩
    obtain ⟨s, rfl⟩ := F.map_surjective s
    exact (congrArg (τ' P') (by simp)).trans
      ((map_comp_compare (τ := τ) b hF P (s ≫ g)).trans (hg s))

/-- **Equivalences commute with Serre duality.**  Let `F : C ⥤ D` be a `k`-linear equivalence which
maps `U` into `V`, and let `G : U ⥤ C` and `H : V ⥤ D` have Serre traces.  Then
`F(G(P)) ≅ H(F(P))`, naturally in `P`. -/
def compareIso [F.EssSurj] :
    G ⋙ F ≅ V.lift (U.ι ⋙ F) (fun P ↦ hF _ P.property) ⋙ H :=
  have := a.isIso_compare (τ := τ) b hF
  NatIso.ofComponents (fun P ↦ asIso (compare (τ := τ) b hF P)) fun {P P'} p ↦ by
    change F.map (G.map p) ≫ compare b hF P' = compare b hF P ≫ H.map _
    refine b.hom_ext fun s ↦ ?_
    obtain ⟨s, rfl⟩ := F.map_surjective s
    rw [← F.map_comp_assoc, map_comp_compare, a.comp_map, ← Category.assoc, b.comp_map,
      ← map_comp_compare b hF P, F.map_comp, Category.assoc]
    rfl

end IsSerreTrace

end CategoryTheory
