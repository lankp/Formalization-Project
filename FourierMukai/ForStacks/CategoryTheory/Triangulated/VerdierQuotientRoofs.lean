/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.Triangulated.FullOfQuotient
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientLift

/-!
# Lifting roofs along a localization

Let `L : C ⥤ C'` be a localization functor.  Two morphisms `L(X) ⟵ E ⟶ L(Y)` with the same source
are, up to an isomorphism `L(E') ≅ E`, the images of two morphisms `X ⟵ E' ⟶ Y`.  So a functor `G`
on a quotient of `C` is full if every morphism between its values is represented by a roof in `C'`
whose lift has its first leg invertible in the quotient.

These are the steps which verify the condition of the gluing lemma [Lan26m, Lemma 3.4] that the
functor on the Verdier quotients is full.

## Main results

* `CategoryTheory.Functor.exists_map_eq_and_map_eq`: the lift of a roof.
* `CategoryTheory.Functor.full_of_forall_exists_roof`: the criterion for `G` to be full.
* `CategoryTheory.Functor.isZero_obj_of_prop_obj`: the objects which become zero in the quotient.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorem 4.14, proof.

## Tags

Verdier quotient, localization, roof, triangulated category
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

section Roof

variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [HasBinaryBiproducts C]
  [Preadditive C'] (L : C ⥤ C') [L.Additive] (W : MorphismProperty C) [L.IsLocalization W]
  [W.HasRightCalculusOfFractions]

include W in
/-- Let `L : C ⥤ C'` be a localization functor with a calculus of right fractions.  For morphisms
`σ : E ⟶ L(X)` and `γ : E ⟶ L(Y)` there are morphisms `σ' : E' ⟶ X` and `γ' : E' ⟶ Y` and an
isomorphism `ψ : L(E') ≅ E` with `L(σ') = ψ ≫ σ` and `L(γ') = ψ ≫ γ`. -/
theorem exists_map_eq_and_map_eq {X Y : C} {E : C'} (σ : E ⟶ L.obj X) (γ : E ⟶ L.obj Y) :
    ∃ (E' : C) (σ' : E' ⟶ X) (γ' : E' ⟶ Y) (ψ : L.obj E' ≅ E),
      L.map σ' = ψ.hom ≫ σ ∧ L.map γ' = ψ.hom ≫ γ := by
  have := Localization.essSurj L W
  let θ := L.objObjPreimageIso E
  -- the morphism `E₁ ⟶ X ⊞ Y` of the localization, represented by a roof
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L W (X := L.objPreimage E) (Y := X ⊞ Y)
    (θ.hom ≫ (σ ≫ L.map biprod.inl + γ ≫ L.map biprod.inr))
  have hs : IsIso (L.map φ.s) := Localization.inverts L W _ φ.hs
  have h : L.map φ.f = L.map φ.s ≫ θ.hom ≫ (σ ≫ L.map biprod.inl + γ ≫ L.map biprod.inr) := by
    rw [hφ, φ.map_s_comp_map]
  refine ⟨φ.X', φ.f ≫ biprod.fst, φ.f ≫ biprod.snd, asIso (L.map φ.s) ≪≫ θ, ?_, ?_⟩ <;>
    simp [h, ← L.map_comp]

include W in
/-- Let `L : C ⥤ C'` be a localization functor as in `exists_map_eq_and_map_eq`, `H : C ⥤ D`
essentially surjective, and `G` and `P` functors with `H ⋙ G ≅ L ⋙ P`.  Suppose that every morphism
`P(X) ⟶ P(Y)` is represented by a roof `X ⟵ E ⟶ Y` whose first leg lies in a class `V` closed under
isomorphisms, and that `H` inverts the morphisms that `L` sends to `V`.  Then `G` is full. -/
theorem full_of_forall_exists_roof {D D' : Type*} [Category* D] [Category* D'] {H : C ⥤ D}
    [H.EssSurj] {G : D ⥤ D'} {P : C' ⥤ D'} (β : H ⋙ G ≅ L ⋙ P) (V : MorphismProperty C')
    [V.RespectsIso] (hV : ∀ ⦃X Y : C⦄ (σ : X ⟶ Y), V (L.map σ) → IsIso (H.map σ))
    (hP : ∀ ⦃X Y : C'⦄ (φ : P.obj X ⟶ P.obj Y), ∃ (E : C') (σ : E ⟶ X) (γ : E ⟶ Y),
      V σ ∧ P.map σ ≫ φ = P.map γ) : G.Full := by
  refine G.full_of_comp_essSurj H fun X Y μ ↦ ?_
  obtain ⟨E, σ, γ, hσ, h⟩ := hP (β.inv.app X ≫ μ ≫ β.hom.app Y)
  obtain ⟨E', σ', γ', ψ, hσ', hγ'⟩ := L.exists_map_eq_and_map_eq W σ γ
  have : IsIso (H.map σ') := hV σ' (hσ' ▸ (V.cancel_left_of_respectsIso _ _).2 hσ)
  refine ⟨CategoryTheory.inv (H.map σ') ≫ H.map γ', ?_⟩
  rw [G.map_comp, G.map_inv, IsIso.inv_comp_eq, ← cancel_mono (β.hom.app Y)]
  have h₁ := β.hom.naturality σ'
  have h₂ := β.hom.naturality γ'
  simp only [comp_map, hσ', hγ', P.map_comp] at h₁ h₂
  rw [h₂, ← h, ← reassoc_of% h₁, Category.assoc]
  simp

end Roof

section Inverts

variable {C C₁ : Type*} [Category* C] [Category* C₁] [HasZeroObject C] [HasZeroObject C₁]
  [HasShift C ℤ] [HasShift C₁ ℤ] [Preadditive C] [Preadditive C₁]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C₁ n).Additive]
  [Pretriangulated C] [Pretriangulated C₁] [CategoryTheory.IsTriangulated C₁]

/-- Let `q : C ⥤ C₁` be an exact functor and `A` a triangulated subcategory of `C₁`.  If the functor
`C ⥤ C₁ ⥤ C₁/A` sends the objects of `N` to zero, then it inverts the morphisms with cone in `N`. -/
theorem isInvertedBy_trW_comp_Q (q : C ⥤ C₁) [q.CommShift ℤ] [q.IsTriangulated]
    (A : ObjectProperty C₁) [A.IsTriangulated] {N : ObjectProperty C}
    (hN : N ≤ (q ⋙ A.trW.Q).kernel) : N.trW.IsInvertedBy (q ⋙ A.trW.Q) :=
  isInvertedBy_trW_of_le_kernel _ hN

end Inverts

section Quotient

variable {C D C' : Type*} [Category* C] [Category* D] [Category* C'] [HasZeroObject C]
  [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [CategoryTheory.IsTriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F : C ⥤ D} [F.CommShift ℤ]
  [F.IsTriangulated] [F.ReflectsIsomorphisms] {A : ObjectProperty C} [A.IsTriangulated]
  [A.IsClosedUnderIsomorphisms] [Preadditive C'] (q : C ⥤ C') [q.PreservesZeroMorphisms]
  [q.IsLocalization A.trW]

/-- Let the exact functor `F : C ⥤ D` reflect isomorphisms and be surjective on the morphisms from
the objects of `A`.  If `F(X) ⊞ F(X)⟦1⟧` is isomorphic to `F(T)` with `T` in `A`, then `X ⊞ X⟦1⟧`
lies in `A`, and so `X` is zero in the Verdier quotient by `A`. -/
theorem isZero_obj_of_prop_obj
    (hA : ∀ T, A T → ∀ Y, Function.Surjective (F.map : (T ⟶ Y) → (F.obj T ⟶ F.obj Y))) {X T : C}
    (hT : A T) (ϑ : F.obj T ≅ F.obj X ⊞ (F.obj X)⟦(1 : ℤ)⟧) : IsZero (q.obj X) := by
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  obtain ⟨ν, hν⟩ := hA T hT (X ⊞ X⟦(1 : ℤ)⟧) (ϑ ≪≫
    biprod.mapIso (Iso.refl _) ((F.commShiftIso (1 : ℤ)).symm.app X) ≪≫
      (F.mapBiprod X (X⟦(1 : ℤ)⟧)).symm).hom
  have : IsIso (F.map ν) := hν ▸ inferInstance
  have := isIso_of_reflects_iso ν F
  have h : A (X ⊞ X⟦(1 : ℤ)⟧) := A.prop_of_iso (asIso ν) hT
  have h₀ : q.map (𝟙 X) = 0 := (A.map_eq_zero_iff_exists_fac q _).2
    ⟨_, h, biprod.inl, biprod.fst, biprod.inl_fst⟩
  exact (IsZero.iff_id_eq_zero _).2 (by rw [← q.map_id, h₀])

end Quotient

end CategoryTheory.Functor
