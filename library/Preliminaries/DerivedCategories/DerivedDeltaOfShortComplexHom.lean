/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedDeltaOfShortComplexHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedFunctorLongExact

/-!
# Naturality of the connecting morphism in the functors

Let `F ⟶ G ⟶ H` and `F' ⟶ G' ⟶ H'` be complexes of additive functors between abelian categories that
are short exact on injective objects. They have long exact sequences of right derived functors with
the connecting morphisms `CategoryTheory.rightDerivedDelta`.

## Main definitions

* `CategoryTheory.NatTrans.mapHomologicalComplexShortComplexHom`: the morphism of short complexes
  `F(K) ⟶ G(K) ⟶ H(K)` given by a morphism of complexes of functors.

## Main results

* `CategoryTheory.rightDerivedDelta_comp_of_hom`: a morphism `(α, β, γ)` of the complexes of
  functors commutes with the connecting morphisms, `Rⁿγ ≫ δ' = δ ≫ Rⁿ⁺¹α`.
* `CategoryTheory.InjectiveResolution.rightDerivedDelta_comp_of_hom`: the same for the connecting
  morphisms given by an injective resolution.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Category Limits

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  [Abelian A] [Abelian B] {F G H F' G' H' : A ⥤ B}

section Hom

variable [F.Additive] [G.Additive] [H.Additive] [F'.Additive] [G'.Additive] [H'.Additive]
  (i : F ⟶ G) (q : G ⟶ H) (hiq : i ≫ q = 0)
  (i' : F' ⟶ G') (q' : G' ⟶ H') (hiq' : i' ≫ q' = 0)
  (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H')
  (h₁ : i ≫ β = α ≫ i') (h₂ : q ≫ γ = β ≫ q')

include h₁ h₂

/-- The morphism of short complexes from `F(K) ⟶ G(K) ⟶ H(K)` to `F'(K) ⟶ G'(K) ⟶ H'(K)` given by a
morphism of complexes of functors, for a complex `K`. -/
def NatTrans.mapHomologicalComplexShortComplexHom {ι : Type*} (c : ComplexShape ι)
    (K : HomologicalComplex A c) :
    NatTrans.mapHomologicalComplexShortComplex i q hiq c K ⟶
      NatTrans.mapHomologicalComplexShortComplex i' q' hiq' c K where
  τ₁ := (NatTrans.mapHomologicalComplex α c).app K
  τ₂ := (NatTrans.mapHomologicalComplex β c).app K
  τ₃ := (NatTrans.mapHomologicalComplex γ c).app K
  comm₁₂ := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp,
      ← NatTrans.mapHomologicalComplex_comp, h₁]
  comm₂₃ := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp,
      ← NatTrans.mapHomologicalComplex_comp, h₂]

end Hom

section Derived

variable [HasInjectiveResolutions A]
  [F.Additive] [G.Additive] [H.Additive] [F'.Additive] [G'.Additive] [H'.Additive]
  (i : F ⟶ G) (q : G ⟶ H) (hiq : i ≫ q = 0)
  (hinj : ∀ X : A, Injective X → (NatTrans.appShortComplex i q hiq X).ShortExact)
  (i' : F' ⟶ G') (q' : G' ⟶ H') (hiq' : i' ≫ q' = 0)
  (hinj' : ∀ X : A, Injective X → (NatTrans.appShortComplex i' q' hiq' X).ShortExact)
  (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H')
  (h₁ : i ≫ β = α ≫ i') (h₂ : q ≫ γ = β ≫ q')

/-- The derived natural transformation at `X` is the map on cohomology of the complexes `F(P)` and
`F'(P)`, for an injective resolution `P` of `X`. -/
theorem rightDerived_app_eq_conj (a : F ⟶ F') {X : A} (P : InjectiveResolution X) (n : ℕ) :
    (NatTrans.rightDerived a n).app X =
      (P.isoRightDerivedObj' F n).hom ≫
        HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℕ)).app P.cocomplex) n ≫
          (P.isoRightDerivedObj' F' n).inv := by
  rw [homologyMap_comp_isoRightDerivedObj'_inv a P n, Iso.hom_inv_id_assoc]

include hinj hinj' h₁ h₂

/-- A morphism `(α, β, γ)` of complexes of functors commutes with the connecting morphisms given by
an injective resolution, `Rⁿγ ≫ δ' = δ ≫ Rⁿ⁺¹α`. -/
theorem InjectiveResolution.rightDerivedDelta_comp_of_hom {X : A} (P : InjectiveResolution X)
    (n : ℕ) :
    (NatTrans.rightDerived γ n).app X ≫
        InjectiveResolution.rightDerivedDelta i' q' hiq' hinj' P n =
      InjectiveResolution.rightDerivedDelta i q hiq hinj P n ≫
        (NatTrans.rightDerived α (n + 1)).app X := by
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (NatTrans.mapHomologicalComplexShortComplexHom i q hiq i' q' hiq' α β γ h₁ h₂
      (ComplexShape.up ℕ) P.cocomplex)
    (InjectiveResolution.shortExact_map i q hiq hinj P)
    (InjectiveResolution.shortExact_map i' q' hiq' hinj' P) n (n + 1)
    (ComplexShape.up_rel_succ n)
  dsimp only [NatTrans.mapHomologicalComplexShortComplexHom] at hnat
  dsimp only [InjectiveResolution.rightDerivedDelta]
  rw [rightDerived_app_eq_conj γ P n, rightDerived_app_eq_conj α P (n + 1)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hnat]

/-- A morphism `(α, β, γ)` from `F ⟶ G ⟶ H` to `F' ⟶ G' ⟶ H'` commutes with the connecting
morphisms, `Rⁿγ ≫ δ' = δ ≫ Rⁿ⁺¹α`. -/
theorem rightDerivedDelta_comp_of_hom (n : ℕ) :
    NatTrans.rightDerived γ n ≫ rightDerivedDelta i' q' hiq' hinj' n =
      rightDerivedDelta i q hiq hinj n ≫ NatTrans.rightDerived α (n + 1) := by
  ext X
  exact InjectiveResolution.rightDerivedDelta_comp_of_hom i q hiq hinj i' q' hiq' hinj' α β γ
    h₁ h₂ (injectiveResolution X) n

end Derived

end CategoryTheory

end
