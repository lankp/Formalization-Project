/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/ExternalTensorBiproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Bilinear
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteLocallyFreeBiprod

/-!
# Finitely many external tensor products in one

Let `X` and `Y` be schemes over `S` and `F` a module on `X ×_S Y`. Finitely many morphisms `ℰ_l ⊠
𝒢_l ⟶ F`, with `ℰ_l` and `𝒢_l` finite locally free, factor through one morphism `ℰ ⊠ 𝒢 ⟶ F` with `ℰ`
and `𝒢` finite locally free.

## Main results

* `AlgebraicGeometry.isFiniteLocallyFree_zero`: the zero module is finite locally free.
* `AlgebraicGeometry.exists_factor_externalTensorProduct`: the statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ZeroObject

universe u v

noncomputable section

namespace AlgebraicGeometry

/-- The zero module on a scheme is finite locally free. -/
theorem isFiniteLocallyFree_zero (Z : Scheme.{u}) :
    SheafOfModules.IsFiniteLocallyFree (R := Z.ringCatSheaf) (0 : Z.Modules) :=
  DCAG.Perfect.BoundedLocallyFreeComplexes.isFiniteLocallyFree_of_isZero Z 0 (isZero_zero _)

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- Finitely many morphisms out of external tensor products of finite locally free modules factor
through one, for a family indexed by `Fin k`. -/
theorem exists_factor_externalTensorProduct_fin (F : (pullback f g).Modules) :
    ∀ (k : ℕ) (E : Fin k → X.Modules) (G : Fin k → Y.Modules),
      (∀ l, SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) (E l)) →
      (∀ l, SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) (G l)) →
      ∀ φ : (l : Fin k) → (externalTensorProduct f g (E l) (G l) ⟶ F),
      ∃ (E' : X.Modules) (G' : Y.Modules)
        (_ : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E')
        (_ : SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) G')
        (θ : externalTensorProduct f g E' G' ⟶ F), ∀ l,
          ∃ ι : externalTensorProduct f g (E l) (G l) ⟶ externalTensorProduct f g E' G',
            ι ≫ θ = φ l := by
  intro k
  induction k with
  | zero =>
    intro E G _ _ φ
    exact ⟨0, 0, isFiniteLocallyFree_zero X, isFiniteLocallyFree_zero Y, 0, fun l ↦ l.elim0⟩
  | succ k ih =>
    intro E G hE hG φ
    obtain ⟨E'', G'', hE'', hG'', θ'', hfac⟩ :=
      ih (fun j ↦ E j.succ) (fun j ↦ G j.succ) (fun j ↦ hE _) (fun j ↦ hG _)
        (fun j ↦ φ j.succ)
    have := hE 0
    have := hG 0
    refine ⟨E 0 ⊞ E'', G 0 ⊞ G'', SheafOfModules.isFiniteLocallyFree_biprod _ _,
      SheafOfModules.isFiniteLocallyFree_biprod _ _,
      externalTensorProductMap f g biprod.fst biprod.fst ≫ φ 0 +
        externalTensorProductMap f g biprod.snd biprod.snd ≫ θ'', ?_⟩
    refine Fin.cases ⟨externalTensorProductMap f g biprod.inl biprod.inl, ?_⟩ fun j ↦ ?_
    · rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        externalTensorProductMap_comp, externalTensorProductMap_comp]
      simp [externalTensorProductMap_id, externalTensorProductMap_zero_zero]
    · obtain ⟨ι₀, hι₀⟩ := hfac j
      refine ⟨ι₀ ≫ externalTensorProductMap f g biprod.inr biprod.inr, ?_⟩
      rw [Category.assoc, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        externalTensorProductMap_comp, externalTensorProductMap_comp]
      simp [externalTensorProductMap_id, externalTensorProductMap_zero_zero, hι₀]

/-- Finitely many morphisms out of external tensor products of finite locally free modules factor
through one. -/
theorem exists_factor_externalTensorProduct (F : (pullback f g).Modules)
    {Λ : Type v} [Finite Λ] (E : Λ → X.Modules) (G : Λ → Y.Modules)
    (hE : ∀ l, SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) (E l))
    (hG : ∀ l, SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) (G l))
    (φ : (l : Λ) → (externalTensorProduct f g (E l) (G l) ⟶ F)) :
    ∃ (E' : X.Modules) (G' : Y.Modules)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E')
      (_ : SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) G')
      (θ : externalTensorProduct f g E' G' ⟶ F), ∀ l,
        ∃ ι : externalTensorProduct f g (E l) (G l) ⟶ externalTensorProduct f g E' G',
          ι ≫ θ = φ l := by
  obtain ⟨E', G', hE', hG', θ, hfac⟩ :=
    exists_factor_externalTensorProduct_fin f g F (Nat.card Λ)
      (fun j ↦ E ((Finite.equivFin Λ).symm j)) (fun j ↦ G ((Finite.equivFin Λ).symm j))
      (fun j ↦ hE _) (fun j ↦ hG _) (fun j ↦ φ ((Finite.equivFin Λ).symm j))
  refine ⟨E', G', hE', hG', θ, fun l ↦ ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, (Finite.equivFin Λ).symm j = l :=
    ⟨Finite.equivFin Λ l, Equiv.symm_apply_apply _ _⟩
  subst hj
  exact hfac j

end AlgebraicGeometry

end
