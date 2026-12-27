/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.LiftNatTrans
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import StacksFrontier.CategoryTheory.Shift.CommShiftTwoPostcomp

/-!
# Exact functors and derived bifunctors

Let `T` be a bifunctor on a derived category `D(C)` with a canonical morphism
`c : T(K, L) ⟶ P(K, L)` to a bifunctor `P` on complexes, such as the derived tensor product with
its canonical morphism to the total tensor complex, and let `T'`, `P'`, `c'` be the same on another
category.  Suppose that `Ψ` is a functor on `D(C)` induced by a functor `Φ` on complexes, and that
`Φ(P(K, L)) ≅ P'(Φ(K), Φ(L))`.  If every complex has a resolution `L` for which `c(-, L)` and
`c'(-, Φ(L))` are invertible, then

  `Ψ(T(X, Y)) ≅ T'(Ψ(X), Ψ(Y))`,

naturally in `X` and `Y`; for each `Y` the isomorphism commutes with the shifts of `X`.

## Main definitions

* `DerivedCategory.bifunctorTransportIso`: the isomorphism, natural in the first variable.

## Main results

* `DerivedCategory.instCommShiftBifunctorTransportIsoHom`: it commutes with the shifts of the
  first variable.
* `DerivedCategory.bifunctorTransportIso_naturality`: it is natural in the second variable.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace CategoryTheory.NatTrans

variable {K D : Type*} [Category* K] [Category* D] {Q : K ⥤ D} {T : D ⥤ D ⥤ D} {P : K ⥤ K ⥤ K}
  (c : Q ⋙ T ⋙ (Functor.whiskeringLeft _ _ _).obj Q ⟶ P ⋙ (Functor.whiskeringRight _ _ _).obj Q)

/-- For a morphism `c : T(Q(K), Q(L)) ⟶ Q(P(K, L))` of bifunctors and an object `L`, the
morphism `T(Q(-), Q(L)) ⟶ Q(P(-, L))` of functors. -/
def flipAt (L : K) : Q ⋙ T.flip.obj (Q.obj L) ⟶ P.flip.obj L ⋙ Q :=
  c.flipApp L

/-- The component at `M` of the morphism `T(Q(-), Q(L)) ⟶ Q(P(-, L))` is the component of `c` at
`(M, L)`. -/
@[simp]
lemma flipAt_app (L M : K) : (flipAt c L).app M = (c.app M).app L :=
  rfl

/-- A morphism `c : T(Q(K), Q(L)) ⟶ Q(P(K, L))` of bifunctors is natural in the second variable
`L`. -/
lemma flipAt_naturality {L L' : K} (g : L ⟶ L') (M : K) :
    (T.obj (Q.obj M)).map (Q.map g) ≫ (c.app M).app L' =
      (c.app M).app L ≫ Q.map ((P.obj M).map g) :=
  (c.app M).naturality g

instance instCommShiftFlipAt [HasShift K ℤ] [HasShift D ℤ] [Preadditive K] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor K n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Q.CommShift ℤ] [Q.Additive] [T.CommShift₂Int] [P.CommShift₂Int] [NatTrans.CommShift₂Int c]
    (L : K) : NatTrans.CommShift (flipAt c L) ℤ :=
  NatTrans.CommShift₂.commShift_flipApp (τ := c) (h := CommShift₂Setup.int) L

/-- For a morphism `c : T(Q(K), Q(L)) ⟶ Q(P(K, L))` of bifunctors and an object `K`, the
morphism `T(Q(K), Q(-)) ⟶ Q(P(K, -))` of functors. -/
def appAt (M : K) : Q ⋙ T.obj (Q.obj M) ⟶ P.obj M ⋙ Q :=
  c.app M

/-- The component at `L` of the morphism `T(Q(M), Q(-)) ⟶ Q(P(M, -))` is the component of `c` at
`(M, L)`. -/
@[simp]
lemma appAt_app (M L : K) : (appAt c M).app L = (c.app M).app L :=
  rfl

instance instCommShiftAppAt [HasShift K ℤ] [HasShift D ℤ] [Preadditive K] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor K n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Q.CommShift ℤ] [Q.Additive] [T.CommShift₂Int] [P.CommShift₂Int] [NatTrans.CommShift₂Int c]
    (M : K) : NatTrans.CommShift (appAt c M) ℤ :=
  NatTrans.CommShift₂.commShift_app (τ := c) (h := CommShift₂Setup.int) M

end CategoryTheory.NatTrans

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {K' D' : Type*} [Category* K'] [Category* D'] {Q' : K' ⥤ D'}
  {T : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C}
  {P : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ}
  (c : Q ⋙ T ⋙ (Functor.whiskeringLeft _ _ _).obj Q ⟶ P ⋙ (Functor.whiskeringRight _ _ _).obj Q)
  {T' : D' ⥤ D' ⥤ D'} {P' : K' ⥤ K' ⥤ K'}
  (c' : Q' ⋙ T' ⋙ (Functor.whiskeringLeft _ _ _).obj Q' ⟶
    P' ⋙ (Functor.whiskeringRight _ _ _).obj Q')
  {Φ : CochainComplex C ℤ ⥤ K'} {Ψ : DerivedCategory C ⥤ D'} (e : Q ⋙ Ψ ≅ Φ ⋙ Q')
  (t : P ⋙ (Functor.whiskeringRight _ _ _).obj Φ ≅ Φ ⋙ P' ⋙ (Functor.whiskeringLeft _ _ _).obj Φ)

/-! ### The isomorphism at a complex -/

section Complex

variable (L : CochainComplex C ℤ)

/-- The morphism `Ψ(T(K, L)) ⟶ Φ(P(K, L))` induced by `c`, for complexes `K` and `L`. -/
def bifunctorTransportSource :
    Q ⋙ T.flip.obj (Q.obj L) ⋙ Ψ ⟶ (P.flip.obj L ⋙ Φ) ⋙ Q' :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (NatTrans.flipAt c L) Ψ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (P.flip.obj L) e.hom ≫
      (Functor.associator _ _ _).inv

/-- The morphism `Ψ(T(K, L)) ⟶ Φ(P(K, L))` is `Ψ(c)` followed by the comparison `e` of `Ψ` with `Φ`
at `P(K, L)`. -/
lemma bifunctorTransportSource_app (K : CochainComplex C ℤ) :
    (bifunctorTransportSource c e L).app K =
      Ψ.map ((c.app K).app L) ≫ e.hom.app ((P.obj K).obj L) := by
  simp [bifunctorTransportSource]

/-- The morphism `T'(Ψ(K), Ψ(L)) ⟶ P'(Φ(K), Φ(L))` induced by `c'`, for complexes `K` and
`L`. -/
def bifunctorTransportTarget :
    Q ⋙ Ψ ⋙ T'.flip.obj (Ψ.obj (Q.obj L)) ⟶ (Φ ⋙ P'.flip.obj (Φ.obj L)) ⋙ Q' :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e.hom _ ≫
    Functor.whiskerLeft (Φ ⋙ Q') (T'.flip.map (e.hom.app L)) ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft Φ (NatTrans.flipAt c' (Φ.obj L)) ≫ (Functor.associator _ _ _).inv

/-- The morphism `T'(Ψ(K), Ψ(L)) ⟶ P'(Φ(K), Φ(L))` is the comparison `e` of `Ψ` with `Φ`, first in
the variable `K`, then in the variable `L`, followed by `c'`. -/
lemma bifunctorTransportTarget_app (K : CochainComplex C ℤ) :
    (bifunctorTransportTarget c' e L).app K =
      (T'.map (e.hom.app K)).app (Ψ.obj (Q.obj L)) ≫
        (T'.obj (Q'.obj (Φ.obj K))).map (e.hom.app L) ≫ (c'.app (Φ.obj K)).app (Φ.obj L) := by
  simp [bifunctorTransportTarget]

/-- The isomorphism `Φ(P(K, L)) ≅ P'(Φ(K), Φ(L))` for a fixed complex `L`, natural in `K`. -/
def bifunctorTransportComplexIso : P.flip.obj L ⋙ Φ ≅ Φ ⋙ P'.flip.obj (Φ.obj L) :=
  ((flipFunctor _ _ _).mapIso t).app L

omit [HasDerivedCategory C] in
/-- The component at `K` of the isomorphism `Φ(P(K, L)) ≅ P'(Φ(K), Φ(L))` for a fixed `L` is the
component of `t` at `(K, L)`. -/
lemma bifunctorTransportComplexIso_hom_app (K : CochainComplex C ℤ) :
    (bifunctorTransportComplexIso t L).hom.app K = (t.hom.app K).app L :=
  rfl

instance [IsIso (NatTrans.flipAt c L)] : IsIso (bifunctorTransportSource c e L) := by
  dsimp only [bifunctorTransportSource]
  infer_instance

instance [IsIso (NatTrans.flipAt c' (Φ.obj L))] : IsIso (bifunctorTransportTarget c' e L) := by
  dsimp only [bifunctorTransportTarget]
  infer_instance

variable [IsIso (NatTrans.flipAt c L)] [IsIso (NatTrans.flipAt c' (Φ.obj L))]

/-- For a complex `L` at which `c` and `c'` are invertible, the isomorphism
`Ψ(T(X, L)) ≅ T'(Ψ(X), Ψ(L))`, natural in `X`. -/
def bifunctorTransportQIso :
    T.flip.obj (Q.obj L) ⋙ Ψ ≅ Ψ ⋙ T'.flip.obj (Ψ.obj (Q.obj L)) :=
  liftNatIso (asIso (bifunctorTransportSource c e L) ≪≫
    Functor.isoWhiskerRight (bifunctorTransportComplexIso t L) Q' ≪≫
      (asIso (bifunctorTransportTarget c' e L)).symm)

/-- For complexes `K` and `L` such that `c` is invertible at `L` and `c'` at `Φ(L)`, the isomorphism
`Ψ(T(K, L)) ≅ T'(Ψ(K), Ψ(L))` followed by the morphism to `P'(Φ(K), Φ(L))` is the morphism to
`Φ(P(K, L))` followed by the isomorphism `t : Φ(P(K, L)) ≅ P'(Φ(K), Φ(L))`. -/
@[reassoc]
lemma bifunctorTransportQIso_hom_app_comp (K : CochainComplex C ℤ) :
    (bifunctorTransportQIso c c' e t L).hom.app (Q.obj K) ≫
        (bifunctorTransportTarget c' e L).app K =
      (bifunctorTransportSource c e L).app K ≫ Q'.map ((t.hom.app K).app L) := by
  have h : (asIso (bifunctorTransportTarget c' e L)).inv.app K ≫
      (bifunctorTransportTarget c' e L).app K = 𝟙 _ :=
    (asIso (bifunctorTransportTarget c' e L)).inv_hom_id_app K
  simp only [bifunctorTransportQIso, liftNatIso_hom, liftNatTrans_app_Q, Iso.trans_hom,
    NatTrans.comp_app, asIso_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Iso.symm_hom, Category.assoc, bifunctorTransportComplexIso_hom_app, h]
  exact congrArg _ (Category.comp_id _)

end Complex

/-- The morphism `bifunctorTransportSource` is natural in `L`. -/
lemma bifunctorTransportSource_app_naturality {L L' : CochainComplex C ℤ} (g : L ⟶ L')
    (K : CochainComplex C ℤ) :
    Ψ.map ((T.obj (Q.obj K)).map (Q.map g)) ≫ (bifunctorTransportSource c e L').app K =
      (bifunctorTransportSource c e L).app K ≫ Q'.map (Φ.map ((P.obj K).map g)) := by
  have h := e.hom.naturality ((P.obj K).map g)
  dsimp at h
  rw [bifunctorTransportSource_app, bifunctorTransportSource_app, ← Ψ.map_comp_assoc,
    NatTrans.flipAt_naturality, Ψ.map_comp_assoc, h, Category.assoc]

/-- The morphism `bifunctorTransportTarget` is natural in `L`. -/
lemma bifunctorTransportTarget_app_naturality {L L' : CochainComplex C ℤ} (g : L ⟶ L')
    (K : CochainComplex C ℤ) :
    (T'.obj (Ψ.obj (Q.obj K))).map (Ψ.map (Q.map g)) ≫ (bifunctorTransportTarget c' e L').app K =
      (bifunctorTransportTarget c' e L).app K ≫ Q'.map ((P'.obj (Φ.obj K)).map (Φ.map g)) := by
  have h := e.hom.naturality g
  have h' := congrArg (T'.obj (Q'.obj (Φ.obj K))).map h
  simp only [Functor.map_comp] at h'
  rw [bifunctorTransportTarget_app, bifunctorTransportTarget_app, NatTrans.naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [reassoc_of% h', NatTrans.flipAt_naturality]
  simp only [Category.assoc]

/-- The isomorphism `bifunctorTransportQIso` is natural for morphisms of complexes. -/
lemma bifunctorTransportQIso_naturality_of_map {L L' : CochainComplex C ℤ} (g : L ⟶ L')
    [IsIso (NatTrans.flipAt c L)] [IsIso (NatTrans.flipAt c' (Φ.obj L))]
    [IsIso (NatTrans.flipAt c L')] [IsIso (NatTrans.flipAt c' (Φ.obj L'))] :
    Functor.whiskerRight (T.flip.map (Q.map g)) Ψ ≫ (bifunctorTransportQIso c c' e t L').hom =
      (bifunctorTransportQIso c c' e t L).hom ≫
        Functor.whiskerLeft Ψ (T'.flip.map (Ψ.map (Q.map g))) := by
  refine natTrans_ext_of_Q fun K ↦ ?_
  have hS := bifunctorTransportSource_app_naturality c e g K
  have hT := bifunctorTransportTarget_app_naturality c' e g K
  have ht := congrArg Q'.map ((t.hom.app K).naturality g)
  simp only [Functor.map_comp] at ht
  rw [← cancel_mono ((bifunctorTransportTarget c' e L').app K)]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.flip_map_app, Category.assoc, hT, bifunctorTransportQIso_hom_app_comp,
    bifunctorTransportQIso_hom_app_comp_assoc, reassoc_of% hS]
  exact congrArg _ ht

variable (hres : ∀ K : CochainComplex C ℤ, ∃ (L : CochainComplex C ℤ) (s : L ⟶ K), QuasiIso s ∧
  IsIso (NatTrans.flipAt c L) ∧ IsIso (NatTrans.flipAt c' (Φ.obj L)))

include hres in
/-- The isomorphism `bifunctorTransportQIso` is natural for morphisms of the derived
category. -/
lemma bifunctorTransportQIso_naturality {L L' : CochainComplex C ℤ} (φ : Q.obj L ⟶ Q.obj L')
    [IsIso (NatTrans.flipAt c L)] [IsIso (NatTrans.flipAt c' (Φ.obj L))]
    [IsIso (NatTrans.flipAt c L')] [IsIso (NatTrans.flipAt c' (Φ.obj L'))] :
    Functor.whiskerRight (T.flip.map φ) Ψ ≫ (bifunctorTransportQIso c c' e t L').hom =
      (bifunctorTransportQIso c c' e t L).hom ≫ Functor.whiskerLeft Ψ (T'.flip.map (Ψ.map φ)) := by
  obtain ⟨K, s, _, g, rfl⟩ := right_fac φ
  obtain ⟨W, r, hr, _, _⟩ := hres K
  have : IsIso (Q.map (r ≫ s)) := by rw [Functor.map_comp]; infer_instance
  have hg : inv (Q.map s) ≫ Q.map g = inv (Q.map (r ≫ s)) ≫ Q.map (r ≫ g) := by simp
  have h₁ := bifunctorTransportQIso_naturality_of_map c c' e t (r ≫ s)
  have h₂ := bifunctorTransportQIso_naturality_of_map c c' e t (r ≫ g)
  rw [hg, ← cancel_epi (Functor.whiskerRight (T.flip.map (Q.map (r ≫ s))) Ψ), reassoc_of% h₁,
    ← Functor.whiskerRight_comp_assoc, ← Functor.whiskerLeft_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, IsIso.hom_inv_id_assoc, h₂]

/-! ### The isomorphism at an object of the derived category -/

section Object

variable (Y : DerivedCategory C)

/-- A complex representing `Y` at which `c` and `c'` are invertible. -/
def bifunctorTransportRep : CochainComplex C ℤ :=
  (hres (Q.objPreimage Y)).choose

/-- The isomorphism from `bifunctorTransportRep` to `Y` in the derived category. -/
def bifunctorTransportRepIso : Q.obj (bifunctorTransportRep c c' hres Y) ≅ Y :=
  haveI : IsIso (Q.map (X := bifunctorTransportRep c c' hres Y)
      (hres (Q.objPreimage Y)).choose_spec.choose) :=
    (isIso_Q_map_iff_quasiIso _ _).2 (hres (Q.objPreimage Y)).choose_spec.choose_spec.1
  asIso (Q.map (hres (Q.objPreimage Y)).choose_spec.choose) ≪≫ Q.objObjPreimageIso Y

instance : IsIso (NatTrans.flipAt c (bifunctorTransportRep c c' hres Y)) :=
  (hres (Q.objPreimage Y)).choose_spec.choose_spec.2.1

instance : IsIso (NatTrans.flipAt c' (Φ.obj (bifunctorTransportRep c c' hres Y))) :=
  (hres (Q.objPreimage Y)).choose_spec.choose_spec.2.2

/-- The isomorphism `Ψ(T(X, Y)) ≅ T'(Ψ(X), Ψ(Y))` for an object `Y` of the derived category,
natural in `X`. -/
def bifunctorTransportIso : T.flip.obj Y ⋙ Ψ ≅ Ψ ⋙ T'.flip.obj (Ψ.obj Y) :=
  Functor.isoWhiskerRight (T.flip.mapIso (bifunctorTransportRepIso c c' hres Y).symm) Ψ ≪≫
    bifunctorTransportQIso c c' e t (bifunctorTransportRep c c' hres Y) ≪≫
      Functor.isoWhiskerLeft Ψ
        (T'.flip.mapIso (Ψ.mapIso (bifunctorTransportRepIso c c' hres Y)))

/-- The isomorphism `Ψ(T(X, Y)) ≅ T'(Ψ(X), Ψ(Y))` is natural in `Y`. -/
lemma bifunctorTransportIso_naturality {Y Y' : DerivedCategory C} (f : Y ⟶ Y') :
    Functor.whiskerRight (T.flip.map f) Ψ ≫ (bifunctorTransportIso c c' e t hres Y').hom =
      (bifunctorTransportIso c c' e t hres Y).hom ≫
        Functor.whiskerLeft Ψ (T'.flip.map (Ψ.map f)) := by
  have h := bifunctorTransportQIso_naturality c c' e t hres
    ((bifunctorTransportRepIso c c' hres Y).hom ≫ f ≫ (bifunctorTransportRepIso c c' hres Y').inv)
  rw [← cancel_epi (Functor.whiskerRight
      (T.flip.map (bifunctorTransportRepIso c c' hres Y).hom) Ψ),
    ← cancel_mono (Functor.whiskerLeft Ψ
      (T'.flip.map (Ψ.map (bifunctorTransportRepIso c c' hres Y').inv)))]
  simp only [bifunctorTransportIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.mapIso_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Category.assoc,
    ← Functor.whiskerLeft_comp, ← Functor.whiskerRight_comp_assoc, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  simpa using h

/-- For a complex `L` at which `c` and `c'` are invertible, `bifunctorTransportIso` is
`bifunctorTransportQIso`. -/
lemma bifunctorTransportIso_hom_Q (L : CochainComplex C ℤ) [IsIso (NatTrans.flipAt c L)]
    [IsIso (NatTrans.flipAt c' (Φ.obj L))] :
    (bifunctorTransportIso c c' e t hres (Q.obj L)).hom =
      (bifunctorTransportQIso c c' e t L).hom := by
  have h := bifunctorTransportQIso_naturality c c' e t hres
    (bifunctorTransportRepIso c c' hres (Q.obj L)).inv
  simp only [bifunctorTransportIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.mapIso_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
  rw [reassoc_of% h, ← Functor.whiskerLeft_comp, ← Functor.map_comp, ← Functor.map_comp,
    Iso.inv_hom_id]
  simp

/-- The value of `bifunctorTransportIso` on complexes, under the canonical morphisms `c` and
`c'`. -/
lemma bifunctorTransportIso_hom_app_comp (K L : CochainComplex C ℤ) :
    (bifunctorTransportIso c c' e t hres (Q.obj L)).hom.app (Q.obj K) ≫
        (bifunctorTransportTarget c' e L).app K =
      (bifunctorTransportSource c e L).app K ≫ Q'.map ((t.hom.app K).app L) := by
  obtain ⟨W, s, hs, _, _⟩ := hres L
  have h₀ := NatTrans.congr_app (bifunctorTransportIso_naturality c c' e t hres (Q.map s))
    (Q.obj K)
  have h₁ := bifunctorTransportQIso_hom_app_comp c c' e t W K
  have hS := bifunctorTransportSource_app_naturality c e s K
  have hT := bifunctorTransportTarget_app_naturality c' e s K
  have ht := congrArg Q'.map ((t.hom.app K).naturality s)
  rw [← bifunctorTransportIso_hom_Q c c' e t hres W] at h₁
  simp only [Functor.map_comp] at ht
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.flip_map_app] at h₀
  rw [← cancel_epi (Ψ.map ((T.obj (Q.obj K)).map (Q.map s))), reassoc_of% h₀, hT,
    reassoc_of% h₁, reassoc_of% hS]
  exact congrArg _ ht.symm

end Object

/-! ### Compatibility with the shifts -/

section Shift

variable [HasShift K' ℤ] [HasShift D' ℤ] [Preadditive K'] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor K' n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Q'.CommShift ℤ] [Q'.Additive] [Φ.CommShift ℤ] [Φ.Additive] [Ψ.CommShift ℤ]
  [NatTrans.CommShift e.hom ℤ] [T.CommShift₂Int] [P.CommShift₂Int] [T'.CommShift₂Int]
  [P'.CommShift₂Int] [∀ L, NatTrans.CommShift (NatTrans.flipAt c L) ℤ]
  [∀ L, NatTrans.CommShift (NatTrans.flipAt c' L) ℤ] [NatTrans.CommShift₂Int t.hom]
  (L : CochainComplex C ℤ)

instance instCommShiftBifunctorTransportSource :
    NatTrans.CommShift (bifunctorTransportSource c e L) ℤ := by
  dsimp only [bifunctorTransportSource]
  infer_instance

instance instCommShiftBifunctorTransportTarget :
    NatTrans.CommShift (bifunctorTransportTarget c' e L) ℤ := by
  dsimp only [bifunctorTransportTarget]
  infer_instance

instance instCommShiftBifunctorTransportComplexIsoHom :
    NatTrans.CommShift (bifunctorTransportComplexIso t L).hom ℤ :=
  NatTrans.CommShift₂.commShift_flipApp (τ := t.hom) (h := CommShift₂Setup.int) L

instance instCommShiftBifunctorTransportQIsoHom [IsIso (NatTrans.flipAt c L)]
    [IsIso (NatTrans.flipAt c' (Φ.obj L))] :
    NatTrans.CommShift (bifunctorTransportQIso c c' e t L).hom ℤ := by
  have : NatTrans.CommShift (asIso (bifunctorTransportTarget c' e L)).hom ℤ :=
    instCommShiftBifunctorTransportTarget c' e L
  have : NatTrans.CommShift (asIso (bifunctorTransportSource c e L) ≪≫
      Functor.isoWhiskerRight (bifunctorTransportComplexIso t L) Q' ≪≫
        (asIso (bifunctorTransportTarget c' e L)).symm).hom ℤ := by
    simp only [Iso.trans_hom, asIso_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
    infer_instance
  exact instCommShiftLiftNatTrans _

/-- The isomorphism `Ψ(T(X, Y)) ≅ T'(Ψ(X), Ψ(Y))` commutes with the shifts of `X`. -/
instance instCommShiftBifunctorTransportIsoHom (Y : DerivedCategory C) :
    NatTrans.CommShift (bifunctorTransportIso c c' e t hres Y).hom ℤ := by
  simp only [bifunctorTransportIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.mapIso_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

end Shift

end DerivedCategory
