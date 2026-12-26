/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.CompatibleLifts
public import FourierMukai.ForMathlib.Algebra.Homology.FromSingle
public import StacksFrontier.Algebra.Homology.DerivedCategory.HomToInjectiveSingle
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjectiveHomotopy

/-!
# Lifting cocycles through a sequence of K-injective complexes

Let `G₀ ⟶ G₁ ⟶ ⋯` be a sequence of cochain complexes with a cocone `Gᵣ ⟶ I`, all K-injective.
Cocycles of `I` on an object `M` lift to some `Gᵣ` up to coboundaries as soon as the morphisms
`M[-n] ⟶ I` of the derived category factor through some `Gᵣ`, and coboundaries are detected by some
`Gᵣ` as soon as a morphism `M[-n] ⟶ Gᵣ` which vanishes in `I` vanishes in some `Gᵣ'`.

## Main results

* `CochainComplex.liftsCocycles_of_exists_fac`
* `CochainComplex.detectsCoboundaries_of_exists_eq_zero`
-/

public section

open CategoryTheory

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] {I : CochainComplex C ℤ} {M : C}

variable [HasDerivedCategory C] {G : ℕ ⥤ CochainComplex C ℤ} (c : ∀ r, G.obj r ⟶ I)

/-- Cocycles on `M` lift up to coboundaries if the morphisms `M[-n] ⟶ I` of the derived category
factor through the terms of the sequence. -/
theorem liftsCocycles_of_exists_fac [∀ r, (G.obj r).IsKInjective] [I.IsKInjective] {m n p : ℤ}
    (hm : m + 1 = n) (hp : n + 1 = p)
    (h : ∀ (r : ℕ) (z : DerivedCategory.Q.obj ((singleFunctor C n).obj M) ⟶
      DerivedCategory.Q.obj I), ∃ (r' : ℕ) (_ : r ≤ r')
        (w : DerivedCategory.Q.obj ((singleFunctor C n).obj M) ⟶
          DerivedCategory.Q.obj (G.obj r')), w ≫ DerivedCategory.Q.map (c r') = z) :
    LiftsCocycles G c M m n p := by
  intro r z hz
  obtain ⟨r', hr, w, hw⟩ := h r (DerivedCategory.Q.map (fromSingle hp z hz))
  obtain ⟨w, rfl⟩ := DerivedCategory.Q_map_surjective_of_isKInjective _ _ w
  rw [← Functor.map_comp] at hw
  obtain ⟨y, hy⟩ := exists_toCocycle_eq_add_of_homotopy (homotopyOfQMapEq hw.symm) hm
  exact ⟨r', hr, toCocycle w, y, toCocycle_comp_d w p, by simpa using hy⟩

/-- Coboundaries on `M` are detected if every morphism `M[-n] ⟶ Gᵣ` of the derived category which
vanishes in `I` vanishes in a later term of the sequence. -/
theorem detectsCoboundaries_of_exists_eq_zero [∀ r, (G.obj r).IsKInjective] {m n p : ℤ}
    (hm : m + 1 = n) (hp : n + 1 = p)
    (h : ∀ (r : ℕ) (w : DerivedCategory.Q.obj ((singleFunctor C n).obj M) ⟶
      DerivedCategory.Q.obj (G.obj r)), w ≫ DerivedCategory.Q.map (c r) = 0 →
        ∃ (r' : ℕ) (hr : r ≤ r'), w ≫ DerivedCategory.Q.map (G.map (homOfLE hr)) = 0) :
    DetectsCoboundaries G c M m n p := by
  intro r w y hw hy
  have hw' : DerivedCategory.Q.map (fromSingle hp w hw ≫ c r) = 0 := by
    rw [DerivedCategory.Q_map_eq_of_homotopy _
      (homotopyFromSingle hm (fromSingle hp w hw ≫ c r) 0 y (by simp [hy])),
      Functor.map_zero]
  obtain ⟨r', hr, hr'⟩ := h r (DerivedCategory.Q.map (fromSingle hp w hw))
    (by rw [← Functor.map_comp, hw'])
  rw [← Functor.map_comp, ← Functor.map_zero DerivedCategory.Q] at hr'
  obtain ⟨e, he⟩ := exists_toCocycle_eq_add_of_homotopy (homotopyOfQMapEq hr') hm
  exact ⟨r', hr, e, by simpa using he⟩

end CochainComplex
