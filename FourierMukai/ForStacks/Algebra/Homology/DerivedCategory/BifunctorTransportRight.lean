/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.BifunctorTransport
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionUnitCoherence

/-!
# Exact functors and derived bifunctors, in the second variable

In the situation of `FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.BifunctorTransport`,
the isomorphism `Ψ(T(X, Y)) ≅ T'(Ψ(X), Ψ(Y))` commutes, for each `X`, with the shifts of `Y`.

## Main definitions

* `DerivedCategory.bifunctorTransportRight`: the isomorphism, as a morphism of functors of `Y`.

## Main results

* `DerivedCategory.commShift_bifunctorTransportRight`: it commutes with the shifts of `Y`.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public section

open CategoryTheory

noncomputable section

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

/-- The morphism `Ψ(T(K, L)) ⟶ Φ(P(K, L))` induced by `c`, natural in the complex `L`. -/
def bifunctorTransportSourceRight (K : CochainComplex C ℤ) :
    Q ⋙ T.obj (Q.obj K) ⋙ Ψ ⟶ (P.obj K ⋙ Φ) ⋙ Q' :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (NatTrans.appAt c K) Ψ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (P.obj K) e.hom ≫
      (Functor.associator _ _ _).inv

/-- The morphism `Ψ(T(K, L)) ⟶ Φ(P(K, L))` natural in `L` has the same components as the one natural
in `K`. -/
lemma bifunctorTransportSourceRight_app (K L : CochainComplex C ℤ) :
    (bifunctorTransportSourceRight c e K).app L = (bifunctorTransportSource c e L).app K := by
  rw [bifunctorTransportSource_app]
  simp [bifunctorTransportSourceRight]

/-- The morphism `T'(Ψ(K), Ψ(L)) ⟶ P'(Φ(K), Φ(L))` induced by `c'`, natural in the complex
`L`. -/
def bifunctorTransportTargetRight (K : CochainComplex C ℤ) :
    Q ⋙ Ψ ⋙ T'.obj (Ψ.obj (Q.obj K)) ⟶ (Φ ⋙ P'.obj (Φ.obj K)) ⋙ Q' :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerLeft (Q ⋙ Ψ) (T'.map (e.hom.app K)) ≫
    Functor.whiskerRight e.hom _ ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft Φ (NatTrans.appAt c' (Φ.obj K)) ≫ (Functor.associator _ _ _).inv

/-- The morphism `T'(Ψ(K), Ψ(L)) ⟶ P'(Φ(K), Φ(L))` natural in `L` has the same components as the one
natural in `K`. -/
lemma bifunctorTransportTargetRight_app (K L : CochainComplex C ℤ) :
    (bifunctorTransportTargetRight c' e K).app L = (bifunctorTransportTarget c' e L).app K := by
  rw [bifunctorTransportTarget_app]
  simp [bifunctorTransportTargetRight]

variable (hres : ∀ K : CochainComplex C ℤ, ∃ (L : CochainComplex C ℤ) (s : L ⟶ K), QuasiIso s ∧
  IsIso (NatTrans.flipAt c L) ∧ IsIso (NatTrans.flipAt c' (Φ.obj L)))

/-- For an object `X` of the derived category, the isomorphism `Ψ(T(X, Y)) ≅ T'(Ψ(X), Ψ(Y))` as a
morphism of functors of `Y`. -/
def bifunctorTransportRight (X : DerivedCategory C) : T.obj X ⋙ Ψ ⟶ Ψ ⋙ T'.obj (Ψ.obj X) where
  app Y := (bifunctorTransportIso c c' e t hres Y).hom.app X
  naturality _ _ f := NatTrans.congr_app (bifunctorTransportIso_naturality c c' e t hres f) X

/-- The morphism `bifunctorTransportRight` at isomorphic objects `X`. -/
lemma bifunctorTransportRight_of_iso {X X' : DerivedCategory C} (i : X ≅ X') :
    bifunctorTransportRight c c' e t hres X' =
      Functor.whiskerRight (T.map i.inv) Ψ ≫ bifunctorTransportRight c c' e t hres X ≫
        Functor.whiskerLeft Ψ (T'.map (Ψ.map i.hom)) := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  have h := (bifunctorTransportIso c c' e t hres Y).hom.naturality i.hom
  have h' : Ψ.map ((T.map i.inv).app Y) ≫ Ψ.map ((T.map i.hom).app Y) = 𝟙 _ := by
    rw [← Ψ.map_comp, ← NatTrans.comp_app, ← T.map_comp, i.inv_hom_id]
    simp
  dsimp [bifunctorTransportRight] at h ⊢
  rw [← h, reassoc_of% h']

section Shift

variable [HasShift K' ℤ] [HasShift D' ℤ] [Preadditive K'] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor K' n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Q'.CommShift ℤ] [Φ.CommShift ℤ] [Φ.Additive] [Ψ.CommShift ℤ]
  [NatTrans.CommShift e.hom ℤ] [T.CommShift₂Int] [P.CommShift₂Int] [T'.CommShift₂Int]
  [P'.CommShift₂Int] [∀ K, NatTrans.CommShift (NatTrans.appAt c K) ℤ]
  [∀ K, NatTrans.CommShift (NatTrans.appAt c' K) ℤ] [NatTrans.CommShift₂Int t.hom]

instance instCommShiftBifunctorTransportSourceRight (K : CochainComplex C ℤ) :
    NatTrans.CommShift (bifunctorTransportSourceRight c e K) ℤ := by
  dsimp only [bifunctorTransportSourceRight]
  infer_instance

instance instCommShiftBifunctorTransportTargetRight (K : CochainComplex C ℤ) :
    NatTrans.CommShift (bifunctorTransportTargetRight c' e K) ℤ := by
  dsimp only [bifunctorTransportTargetRight]
  infer_instance

/-- The isomorphism `Φ(P(K, L)) ≅ P'(Φ(K), Φ(L))` for a fixed complex `K`, natural in `L`. -/
def bifunctorTransportComplexRight (K : CochainComplex C ℤ) :
    P.obj K ⋙ Φ ⟶ Φ ⋙ P'.obj (Φ.obj K) :=
  t.hom.app K

instance instCommShiftBifunctorTransportComplexRight (K : CochainComplex C ℤ) :
    NatTrans.CommShift (bifunctorTransportComplexRight t K) ℤ :=
  NatTrans.CommShift₂.commShift_app (τ := t.hom) (h := CommShift₂Setup.int) K

/-- The isomorphism `Ψ(T(X, Y)) ≅ T'(Ψ(X), Ψ(Y))` commutes with the shifts of `Y`. -/
theorem commShift_bifunctorTransportRight (X : DerivedCategory C) :
    NatTrans.CommShift (bifunctorTransportRight c c' e t hres X) ℤ := by
  let V : ObjectProperty (CochainComplex C ℤ) := fun L ↦
    IsIso (NatTrans.flipAt c L) ∧ IsIso (NatTrans.flipAt c' (Φ.obj L))
  have : (V.ι ⋙ Q (C := C)).EssSurj := ⟨fun Y ↦ by
    obtain ⟨L, s, hs, h⟩ := hres (Q.objPreimage Y)
    have := (isIso_Q_map_iff_quasiIso _ s).2 hs
    exact ⟨⟨L, h⟩, ⟨asIso (Q.map s) ≪≫ Q.objObjPreimageIso Y⟩⟩⟩
  have h₀ (K : CochainComplex C ℤ) :
      NatTrans.CommShift (bifunctorTransportRight c c' e t hres (Q.obj K)) ℤ := by
    refine StacksDraft.UnitPullbackComposition.commShift_of_isIso_comp V.ι Q _
      (bifunctorTransportTargetRight c' e K) (bifunctorTransportSourceRight c e K ≫
        Functor.whiskerRight (bifunctorTransportComplexRight t K) Q') inferInstance inferInstance
      (fun L ↦ ?_) fun L ↦ ?_
    · rw [NatTrans.comp_app, bifunctorTransportSourceRight_app, bifunctorTransportTargetRight_app]
      exact bifunctorTransportIso_hom_app_comp c c' e t hres K L
    · have : IsIso (NatTrans.flipAt c' (Φ.obj L.obj)) := L.property.2
      have h : IsIso ((bifunctorTransportTarget c' e L.obj).app K) := inferInstance
      rwa [← bifunctorTransportTargetRight_app] at h
  rw [bifunctorTransportRight_of_iso c c' e t hres (Q.objObjPreimageIso X)]
  infer_instance

end Shift

end DerivedCategory
