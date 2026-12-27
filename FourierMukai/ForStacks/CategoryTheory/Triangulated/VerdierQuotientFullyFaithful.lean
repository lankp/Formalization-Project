/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.VerdierQuotientRoof
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientLift

/-!
# Fully faithful functors between Verdier quotients

Let `F : C₀ ⥤ C` be an additive functor of triangulated categories, and let `A₀` and `A` be
triangulated subcategories of `C₀` and `C`.  Suppose that every morphism from an object `F(X)` to an
object of `A` factors through `F(a)` for a morphism `a : X ⟶ E` with `E` in `A₀`.  Then a morphism
from `F(X)` in the quotient `C/A` is represented by a roof whose first leg is the image of a
morphism of `C₀` with cone in `A₀`.  If moreover `F` is fully faithful, then so is the functor
`C₀/A₀ ⥤ C/A` that it induces.

For the inclusion of a triangulated subcategory, with `A₀` the intersection with `A`, the condition
is Mathlib's `CategoryTheory.ObjectProperty.IsVerdierLeftLocalizing`, and Mathlib has the second
claim.  Here `C₀` need not be given as a subcategory of `C`.

## Main results

* `CategoryTheory.Functor.exists_trW_map_comp_eq`: the roofs.
* `CategoryTheory.Functor.full_and_faithful_of_exists_fac`: the functor on the quotients is fully
  faithful.

## References

* [Lan26m] P. Lank, proof of Lemma 4.12.

## Tags

triangulated category, Verdier quotient, roof, fully faithful functor
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

variable {C₀ C D₀ D : Type*} [Category* C₀] [Category* C] [Category* D₀] [Category* D]
  [HasZeroObject C₀] [HasZeroObject C] [HasShift C₀ ℤ] [HasShift C ℤ] [Preadditive C₀]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C₀] [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  {F : C₀ ⥤ C} [F.PreservesZeroMorphisms] {A₀ : ObjectProperty C₀} {A : ObjectProperty C}
  [A.IsTriangulated]

/-- Suppose that every morphism from `F(X)` to an object of `A` factors through `F(a)` for a
morphism `a` to an object of `A₀`.  Then every morphism `w : F(X) ⟶ Y` of the quotient by `A` is
represented by a roof `F(X) ⟵ F(X') ⟶ Y` whose first leg is the image of a morphism `σ : X' ⟶ X`
with cone in `A₀`. -/
theorem exists_trW_map_comp_eq (q : C ⥤ D) [q.IsLocalization A.trW] {X : C₀}
    (h : ∀ ⦃K : C⦄, A K → ∀ φ : F.obj X ⟶ K,
      ∃ (E : C₀) (_ : A₀ E) (a : X ⟶ E) (b : F.obj E ⟶ K), F.map a ≫ b = φ)
    {Y : C} (w : q.obj (F.obj X) ⟶ q.obj Y) :
    ∃ (X' : C₀) (σ : X' ⟶ X) (v : F.obj X' ⟶ Y), A₀.trW σ ∧ q.map (F.map σ) ≫ w = q.map v := by
  obtain ⟨φ, hφ⟩ := A.exists_rightFraction_map_eq q w
  rw [ObjectProperty.rightFraction_map_eq_iff] at hφ
  obtain ⟨K, ρ, _, hT, hK⟩ := φ.hs
  obtain ⟨E, hE, a, b, hab⟩ := h hK ρ
  obtain ⟨X', σ, _, hT'⟩ := distinguished_cocone_triangle₁ a
  obtain ⟨t, ht⟩ : ∃ t : F.obj X' ⟶ φ.X', F.map σ = t ≫ φ.s :=
    Triangle.coyoneda_exact₂ _ hT (F.map σ) <| by
      have h₀ : σ ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT'
      change F.map σ ≫ ρ = 0
      rw [← hab, ← F.map_comp_assoc, h₀, F.map_zero, zero_comp]
  exact ⟨X', σ, t ≫ φ.f, ⟨E, a, _, hT', hE⟩, by
    rw [ht, q.map_comp, Category.assoc, hφ, q.map_comp]⟩

variable [CategoryTheory.IsTriangulated C₀] [A₀.IsTriangulated] [Preadditive D₀] [Preadditive D]
  (q₀ : C₀ ⥤ D₀) [q₀.IsLocalization A₀.trW] [q₀.Additive] (q : C ⥤ D) [q.IsLocalization A.trW]
  [q.Additive] (G : D₀ ⥤ D) [G.Additive] (α : q₀ ⋙ G ≅ F ⋙ q)

include α in
/-- Let `F : C₀ ⥤ C` be fully faithful, and suppose that every morphism from an object `F(X)` to an
object of `A` factors through an object `F(E)` with `E` in `A₀`.  Then every functor `C₀/A₀ ⥤ C/A`
induced by `F` is fully faithful. -/
theorem full_and_faithful_of_exists_fac [F.Full] [F.Faithful]
    (h : ∀ (X : C₀) ⦃K : C⦄, A K → ∀ φ : F.obj X ⟶ K,
      ∃ (E : C₀) (_ : A₀ E) (a : X ⟶ E) (b : F.obj E ⟶ K), F.map a ≫ b = φ) :
    G.Full ∧ G.Faithful := by
  have := Localization.essSurj q₀ A₀.trW
  have hG {X Y : C₀} (f : X ⟶ Y) : G.map (q₀.map f) =
      α.hom.app X ≫ q.map (F.map f) ≫ α.inv.app Y :=
    (α.hom_inv_id_app_assoc X _).symm.trans (congrArg _ (α.inv.naturality f).symm)
  refine ⟨G.full_of_comp_essSurj q₀ fun X Y w ↦ ?_,
    G.faithful_of_comp_essSurj q₀ fun X Y w w' hw ↦ ?_⟩
  · obtain ⟨X', σ, v, hσ, hv⟩ := exists_trW_map_comp_eq q (h X) (α.inv.app X ≫ w ≫ α.hom.app Y)
    have := Localization.inverts q₀ A₀.trW σ hσ
    refine ⟨CategoryTheory.inv (q₀.map σ) ≫ q₀.map (F.preimage v), ?_⟩
    rw [G.map_comp, ← cancel_epi (G.map (q₀.map σ)), ← G.map_comp_assoc, IsIso.hom_inv_id]
    simp [hG, ← hv]
  · rw [← sub_eq_zero, ← G.map_sub] at hw
    rw [← sub_eq_zero]
    obtain ⟨φ, hφ⟩ := A₀.exists_rightFraction_map_eq q₀ (w - w')
    rw [ObjectProperty.rightFraction_map_eq_iff] at hφ
    have := Localization.inverts q₀ A₀.trW φ.s φ.hs
    have h₀ : q.map (F.map φ.f) = 0 := by
      rw [← cancel_mono (α.inv.app Y), ← cancel_epi (α.hom.app φ.X'), zero_comp, comp_zero, ← hG,
        ← hφ, G.map_comp, hw, comp_zero]
    obtain ⟨K, hK, a, b, hab⟩ := (A.map_eq_zero_iff_exists_fac q _).1 h₀
    obtain ⟨E, hE, a', b', rfl⟩ := h _ hK a
    rw [← cancel_epi (q₀.map φ.s), hφ, comp_zero, A₀.map_eq_zero_iff_exists_fac q₀]
    exact ⟨E, hE, a', F.preimage (b' ≫ b), F.map_injective (by simpa using hab)⟩

end CategoryTheory.Functor
