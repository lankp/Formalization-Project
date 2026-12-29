/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The annihilator of the cohomology of an object of the derived category

Let `R` be a commutative ring and `N` an object of `D(R)`.

## Main definitions

* `DerivedCategory.homologyAnnihilator`: the ideal of the elements of `R` that kill the cohomology
  of `N`.

## Main results

* `DerivedCategory.exists_annihilator_le_of_homologyAnnihilator_le`: for `N` bounded, a prime that
  contains this ideal contains the annihilator of some `Hⁱ(N)`.

## Tags

derived category, cohomology, annihilator
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace DerivedCategory

variable {R : Type u} [CommRing R]

/-- The ideal of the elements of `R` that kill the cohomology of an object of `D(R)`. -/
noncomputable def homologyAnnihilator [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (N : DerivedCategory (ModuleCat.{u} R)) : Ideal R :=
  ⨅ i : ℤ, Module.annihilator R ((homologyFunctor (ModuleCat.{u} R) i).obj N)

/-- An element of `R` is in the annihilator of the cohomology of `N` if and only if it kills every
`Hⁱ(N)`. -/
theorem mem_homologyAnnihilator_iff [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {N : DerivedCategory (ModuleCat.{u} R)} {r : R} :
    r ∈ N.homologyAnnihilator ↔
      ∀ i, ∀ y : (homologyFunctor (ModuleCat.{u} R) i).obj N, r • y = 0 := by
  simp only [homologyAnnihilator, Ideal.mem_iInf, Module.mem_annihilator]

/-- A prime that contains the annihilator of the cohomology of a bounded object contains the
annihilator of one of the cohomology modules. -/
theorem exists_annihilator_le_of_homologyAnnihilator_le
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (N : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    [N.IsGE a] [N.IsLE b] (p : Ideal R) [hp : p.IsPrime] (h : N.homologyAnnihilator ≤ p) :
    ∃ i, Module.annihilator R
      ((homologyFunctor (ModuleCat.{u} R) i).obj N) ≤ p := by
  have hle : (Finset.Icc a b).inf (fun i ↦ Module.annihilator R
      ((homologyFunctor (ModuleCat.{u} R) i).obj N)) ≤ N.homologyAnnihilator := by
    refine le_iInf fun i ↦ ?_
    by_cases hi : i ∈ Finset.Icc a b
    · exact Finset.inf_le hi
    · have hz : IsZero ((homologyFunctor (ModuleCat.{u} R) i).obj N) := by
        rcases lt_or_ge i a with h' | h'
        · exact N.isZero_of_isGE a i h'
        · exact N.isZero_of_isLE b i (not_le.1 fun h'' ↦ hi (Finset.mem_Icc.2 ⟨h', h''⟩))
      have := ModuleCat.subsingleton_of_isZero hz
      rw [Module.annihilator_eq_top_iff.2 this]
      exact le_top
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.inf_le' hp).1 (hle.trans h)
  exact ⟨i, hi⟩

end DerivedCategory
