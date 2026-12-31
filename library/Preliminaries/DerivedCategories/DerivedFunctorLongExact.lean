/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedFunctorLongExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# The long exact sequence of right derived functors for a sequence of functors

Let `F ⟶ G ⟶ H` be natural transformations of additive functors such that
`0 ⟶ F(X) ⟶ G(X) ⟶ H(X) ⟶ 0` is exact for the injective objects `X`. Then the right derived functors
have a long exact sequence `0 ⟶ R⁰F ⟶ R⁰G ⟶ R⁰H ⟶ R¹F ⟶ ⋯`.

## Main definitions

* `CategoryTheory.NatTrans.appShortComplex`: the short complex `F(X) ⟶ G(X) ⟶ H(X)`.
* `CategoryTheory.NatTrans.mapHomologicalComplexShortComplex`: the short complex
  `F(K) ⟶ G(K) ⟶ H(K)` of complexes.
* `CategoryTheory.rightDerivedDelta`: the connecting morphism `RⁿH ⟶ Rⁿ⁺¹F`.

## Main results

* `CategoryTheory.NatTrans.shortExact_mapHomologicalComplexShortComplex`: the sequence
  `0 ⟶ F(K) ⟶ G(K) ⟶ H(K) ⟶ 0` is exact if it is in each degree.
* `CategoryTheory.mono_rightDerived_zero_app`,
  `CategoryTheory.exact_rightDerived_composableArrows₅`: the long exact sequence.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Category Limits ComposableArrows

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  [Abelian A] [Abelian B] {F G H : A ⥤ B}

/-- The short complex `F(X) ⟶ G(X) ⟶ H(X)`. -/
@[simps]
def NatTrans.appShortComplex (i : F ⟶ G) (q : G ⟶ H) (hiq : i ≫ q = 0) (X : A) :
    ShortComplex B :=
  ShortComplex.mk (i.app X) (q.app X) (by rw [← NatTrans.comp_app, hiq]; simp)

section

variable [HasInjectiveResolutions A] [F.Additive] [G.Additive] [H.Additive]
  (i : F ⟶ G) (q : G ⟶ H) (hiq : i ≫ q = 0) {ι : Type*} (c : ComplexShape ι)

/-- The short complex `F(K) ⟶ G(K) ⟶ H(K)` of complexes, for a complex `K`. -/
@[reducible]
def NatTrans.mapHomologicalComplexShortComplex (K : HomologicalComplex A c) :
    ShortComplex (HomologicalComplex B c) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex i c).app K)
    ((NatTrans.mapHomologicalComplex q c).app K) (by
      rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, hiq]
      ext n
      simp)

/-- The morphism of the short complexes `mapHomologicalComplexShortComplex` given by a morphism of
complexes. -/
@[simps]
def NatTrans.mapHomologicalComplexShortComplexMap {K L : HomologicalComplex A c} (phi : K ⟶ L) :
    NatTrans.mapHomologicalComplexShortComplex i q hiq c K ⟶
      NatTrans.mapHomologicalComplexShortComplex i q hiq c L where
  τ₁ := (F.mapHomologicalComplex c).map phi
  τ₂ := (G.mapHomologicalComplex c).map phi
  τ₃ := (H.mapHomologicalComplex c).map phi
  comm₁₂ := (NatTrans.mapHomologicalComplex i c).naturality phi
  comm₂₃ := (NatTrans.mapHomologicalComplex q c).naturality phi

omit [HasInjectiveResolutions A] in
/-- If `0 ⟶ F(Kⁿ) ⟶ G(Kⁿ) ⟶ H(Kⁿ) ⟶ 0` is exact for all `n`, then so is the sequence
`0 ⟶ F(K) ⟶ G(K) ⟶ H(K) ⟶ 0` of complexes. -/
lemma NatTrans.shortExact_mapHomologicalComplexShortComplex (K : HomologicalComplex A c)
    (h : ∀ n, (NatTrans.appShortComplex i q hiq (K.X n)).ShortExact) :
    (NatTrans.mapHomologicalComplexShortComplex i q hiq c K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ h

end

section Derived

/-- In the complex shape of cochain complexes `n` is related to `n + 1`. -/
lemma ComplexShape.up_rel_succ (n : ℕ) : (ComplexShape.up ℕ).Rel n (n + 1) := rfl

variable [HasInjectiveResolutions A] [F.Additive] [G.Additive] [H.Additive]

/-- The isomorphism of `RⁿE(X)` with the cohomology of `E(I)` in degree `n`, for an injective
resolution `I` of `X`. It is `InjectiveResolution.isoRightDerivedObj`, with the cohomology not
written as a value of the homology functor. -/
noncomputable def InjectiveResolution.isoRightDerivedObj' {X : A} (P : InjectiveResolution X)
    (E : A ⥤ B) [E.Additive] (n : ℕ) :
    (E.rightDerived n).obj X ≅
      ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex).homology n :=
  P.isoRightDerivedObj E n

/-- The isomorphism `InjectiveResolution.isoRightDerivedObj'` is natural in the functor. -/
lemma homologyMap_comp_isoRightDerivedObj'_inv (a : F ⟶ G) {X : A}
    (P : InjectiveResolution X) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℕ)).app P.cocomplex) n ≫
        (P.isoRightDerivedObj' G n).inv =
      (P.isoRightDerivedObj' F n).inv ≫ (NatTrans.rightDerived a n).app X := by
  have h : (HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) n).map
        ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℕ)).app P.cocomplex) ≫
        (P.isoRightDerivedObj G n).inv =
      (P.isoRightDerivedObj F n).inv ≫ (NatTrans.rightDerived a n).app X := by
    rw [P.rightDerived_app_eq a n, Iso.inv_hom_id_assoc]
  exact h

variable (i : F ⟶ G) (q : G ⟶ H) (hiq : i ≫ q = 0)
  (hinj : ∀ X : A, Injective X → (NatTrans.appShortComplex i q hiq X).ShortExact)

include hinj

omit [HasInjectiveResolutions A] in
/-- For an injective resolution `I` the sequence `0 ⟶ F(I) ⟶ G(I) ⟶ H(I) ⟶ 0` is exact. -/
lemma InjectiveResolution.shortExact_map {X : A} (P : InjectiveResolution X) :
    (NatTrans.mapHomologicalComplexShortComplex i q hiq (ComplexShape.up ℕ)
      P.cocomplex).ShortExact :=
  NatTrans.shortExact_mapHomologicalComplexShortComplex i q hiq _ _
    fun n ↦ hinj _ (P.injective n)

/-- The connecting morphism `RⁿH(X) ⟶ Rⁿ⁺¹F(X)` given by an injective resolution of `X`. -/
noncomputable def InjectiveResolution.rightDerivedDelta {X : A} (P : InjectiveResolution X)
    (n : ℕ) : (H.rightDerived n).obj X ⟶ (F.rightDerived (n + 1)).obj X :=
  (P.isoRightDerivedObj' H n).hom ≫
    (InjectiveResolution.shortExact_map i q hiq hinj P).δ n (n + 1) (ComplexShape.up_rel_succ n) ≫
      (P.isoRightDerivedObj' F (n + 1)).inv

omit [HasInjectiveResolutions A] in
/-- The connecting morphisms of the sequences `0 ⟶ F(I) ⟶ G(I) ⟶ H(I) ⟶ 0` are natural in the
injective resolution `I`. -/
@[reassoc]
lemma InjectiveResolution.delta_naturality {X Y : A}
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (phi : P.cocomplex ⟶ Q.cocomplex) (n : ℕ) :
    (InjectiveResolution.shortExact_map i q hiq hinj P).δ n (n + 1) (ComplexShape.up_rel_succ n) ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map phi) (n + 1) =
      HomologicalComplex.homologyMap
          ((H.mapHomologicalComplex (ComplexShape.up ℕ)).map phi) n ≫
        (InjectiveResolution.shortExact_map i q hiq hinj Q).δ n (n + 1)
          (ComplexShape.up_rel_succ n) :=
  HomologicalComplex.HomologySequence.δ_naturality
    (NatTrans.mapHomologicalComplexShortComplexMap i q hiq (ComplexShape.up ℕ) phi)
    (InjectiveResolution.shortExact_map i q hiq hinj P)
    (InjectiveResolution.shortExact_map i q hiq hinj Q) n (n + 1) (ComplexShape.up_rel_succ n)

/-- The connecting morphism `RⁿH(X) ⟶ Rⁿ⁺¹F(X)` is natural in `X`. -/
lemma InjectiveResolution.rightDerivedDelta_naturality {X Y : A} (f : X ⟶ Y)
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (phi : P.cocomplex ⟶ Q.cocomplex) (comm : P.ι.f 0 ≫ phi.f 0 = f ≫ Q.ι.f 0) (n : ℕ) :
    (H.rightDerived n).map f ≫ InjectiveResolution.rightDerivedDelta i q hiq hinj Q n =
      InjectiveResolution.rightDerivedDelta i q hiq hinj P n ≫
        (F.rightDerived (n + 1)).map f := by
  dsimp only [InjectiveResolution.rightDerivedDelta]
  simp only [Category.assoc]
  exact (InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc f P Q phi comm H n _).trans
    (_ ≫= ((InjectiveResolution.delta_naturality_assoc i q hiq hinj P Q phi n _).symm.trans
      (_ ≫= (InjectiveResolution.isoRightDerivedObj_inv_naturality f P Q phi comm F (n + 1)).symm)))

/-- The connecting morphism `RⁿH ⟶ Rⁿ⁺¹F`, as a natural transformation. -/
noncomputable def rightDerivedDelta (n : ℕ) : H.rightDerived n ⟶ F.rightDerived (n + 1) where
  app X := InjectiveResolution.rightDerivedDelta i q hiq hinj (injectiveResolution X) n
  naturality _ _ f :=
    InjectiveResolution.rightDerivedDelta_naturality i q hiq hinj f _ _
      (InjectiveResolution.desc f _ _) (InjectiveResolution.desc_commutes_zero f _ _) n

/-- The sequence `RⁿF(X) ⟶ RⁿG(X) ⟶ RⁿH(X) ⟶ Rⁿ⁺¹F(X) ⟶ Rⁿ⁺¹G(X) ⟶ Rⁿ⁺¹H(X)` is exact. -/
lemma exact_rightDerived_composableArrows₅ {X : A} (P : InjectiveResolution X) (n : ℕ) :
    (ComposableArrows.mk₅
      ((NatTrans.rightDerived i n).app X) ((NatTrans.rightDerived q n).app X)
      (InjectiveResolution.rightDerivedDelta i q hiq hinj P n)
      ((NatTrans.rightDerived i (n + 1)).app X)
      ((NatTrans.rightDerived q (n + 1)).app X)).Exact :=
  ComposableArrows.exact_of_iso
    (ComposableArrows.isoMk₅
      (P.isoRightDerivedObj' F n).symm (P.isoRightDerivedObj' G n).symm
      (P.isoRightDerivedObj' H n).symm (P.isoRightDerivedObj' F (n + 1)).symm
      (P.isoRightDerivedObj' G (n + 1)).symm (P.isoRightDerivedObj' H (n + 1)).symm
      (homologyMap_comp_isoRightDerivedObj'_inv i P n)
      (homologyMap_comp_isoRightDerivedObj'_inv q P n)
      (Iso.inv_hom_id_assoc (P.isoRightDerivedObj' H n) _).symm
      (homologyMap_comp_isoRightDerivedObj'_inv i P (n + 1))
      (homologyMap_comp_isoRightDerivedObj'_inv q P (n + 1)))
    (HomologicalComplex.HomologySequence.composableArrows₅_exact
      (InjectiveResolution.shortExact_map i q hiq hinj P) n (n + 1)
      (ComplexShape.up_rel_succ n))

/-- The morphism `R⁰F(X) ⟶ R⁰G(X)` is a monomorphism. -/
lemma mono_rightDerived_zero_app (X : A) : Mono ((NatTrans.rightDerived i 0).app X) := by
  let P := injectiveResolution X
  let S := NatTrans.mapHomologicalComplexShortComplex i q hiq (ComplexShape.up ℕ) P.cocomplex
  have : Mono (S.f.f 0) := (hinj _ (P.injective 0)).mono_f
  have hc : Mono (HomologicalComplex.homologyMap S.f 0 ≫
      (CochainComplex.isoHomologyπ₀
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex)).inv) := by
    rw [CochainComplex.isoHomologyπ₀_inv_naturality]
    infer_instance
  have : Mono (HomologicalComplex.homologyMap S.f 0) :=
    mono_of_mono (HomologicalComplex.homologyMap S.f 0)
      (CochainComplex.isoHomologyπ₀
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex)).inv
  have : Mono ((HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) 0).map S.f) :=
    inferInstanceAs (Mono (HomologicalComplex.homologyMap S.f 0))
  rw [P.rightDerived_app_eq i 0]
  infer_instance

end Derived

end CategoryTheory
