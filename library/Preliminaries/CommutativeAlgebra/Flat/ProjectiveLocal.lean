/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Projective
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresProd

/-!
# Projectivity is local

A module is projective if its localizations at elements that generate the unit ideal are
projective.  The module need not be finitely generated.

## Main results

* `Module.projective_of_localizationAway_span`: projectivity is local on the spectrum.
-/

public section

open TensorProduct

namespace Module

private theorem faithfullyFlat_pi_localizationAway {R ι : Type*} [CommRing R] [Finite ι]
    (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤) :
    Module.FaithfullyFlat R (∀ i, Localization.Away (f i)) := by
  refine .of_comap_surjective fun p ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, f i ∉ p.asIdeal := by
    by_contra h
    push Not at h
    exact p.isPrime.ne_top
      (top_unique (hf ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap
      (algebraMap R (Localization.Away (f i)))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ (f i)]
    exact hi
  exact ⟨q.comap (Pi.evalRingHom _ i), hq⟩

/-- A module is projective if its localizations at `f i` are, where the `f i` generate the unit
ideal. -/
theorem projective_of_localizationAway_span {R ι : Type*} [CommRing R] [Finite ι] (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤) (M : Type*) [AddCommGroup M] [Module R M]
    (h : ∀ i, Module.Projective (Localization.Away (f i)) (Localization.Away (f i) ⊗[R] M)) :
    Module.Projective R M := by
  classical
  have := Fintype.ofFinite ι
  let S := ∀ i, Localization.Away (f i)
  have : Module.FaithfullyFlat R S := faithfullyFlat_pi_localizationAway f hf
  let _ (i : ι) : Algebra S (Localization.Away (f i)) := (Pi.evalRingHom _ i).toAlgebra
  have (i : ι) : IsScalarTower R S (Localization.Away (f i)) := .of_algebraMap_eq fun _ ↦ rfl
  have (i : ι) : Module.Projective S (Localization.Away (f i)) :=
    let single := LinearMap.single S (fun i ↦ Localization.Away (f i)) i
    let incl : Localization.Away (f i) →ₗ[S] S :=
      { toFun x := single x
        map_add' x y := single.map_add x y
        map_smul' s x := single.map_smul s x }
    .of_split incl (Algebra.linearMap S _) (by
      ext x
      exact Pi.single_eq_same (M := fun j ↦ Localization.Away (f j)) i x)
  have (i : ι) : Module.Projective S (Localization.Away (f i) ⊗[R] M) :=
    .trans S (Localization.Away (f i)) _
  let e : S ⊗[R] M ≃ₗ[S] ∀ i, Localization.Away (f i) ⊗[R] M :=
    { TensorProduct.piLeft R M (fun i ↦ Localization.Away (f i)) with
      map_smul' s x := by
        induction x with
        | add x y hx hy => simp_all
        | tmul a m => ext i; exact TensorProduct.smul_tmul' (s i) (a i) m }
  have := Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype.trans e.symm)
  exact .of_projective_tensorProduct S

end Module
