/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/LocalizedModuleHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison

/-!
# Localization of modules and the cohomology of complexes

Let `R` be a commutative ring and `S` a submonoid of `R`. Localization at `S` is exact, so a map
of complexes of `R`-modules which is a localization at `S` in every degree induces a localization
at `S` on every cohomology module. This file records that statement together with what it takes
to carry a cohomological localization through a total tensor product with a K-flat complex.

## Main results

* `CochainComplex.isLocalizedModule_homologyMap`: a degreewise localization of complexes induces
  a localization on cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- An element of a complex of modules killed by the differential is a cycle. -/
theorem exists_cycles_of_d_eq_zero (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (x : K.X n) (hx : K.d n (n + 1) x = 0) : ∃ z : K.cycles n, K.iCycles n z = x := by
  let S := ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (K.iCycles_d n (n + 1))
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S
    (K.cyclesIsKernel n (n + 1) (by simp))
  exact (ShortComplex.moduleCat_exact_iff S).mp hS x hx

/-- Every homology class is represented by a cycle. -/
theorem exists_homologyπ_eq (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (x : K.homology n) : ∃ z : K.cycles n, K.homologyπ n z = x :=
  (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance x

end CochainComplex

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- Multiplication by an element of `S` is bijective on the target of a localization map. -/
theorem bijective_smul_of_isLocalizedModule {S : Submonoid R} {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M') [IsLocalizedModule S f]
    (s : S) : Function.Bijective (fun y : M' => (s : R) • y) := by
  have := IsLocalizedModule.map_units f s
  rw [Module.End.isUnit_iff] at this
  exact this

open CochainComplex.KFlat in
/-- **A degreewise localization of complexes localizes cohomology.** If every component of a
map of complexes of `R`-modules is a localization at `S`, so is the map it induces on each
cohomology module. -/
theorem isLocalizedModule_homologyMap (S : Submonoid R)
    {Y Y' : CochainComplex (ModuleCat.{v} R) ℤ} (ℓ : Y ⟶ Y')
    (h : ∀ i, IsLocalizedModule S (ℓ.f i).hom) (n : ℤ) :
    IsLocalizedModule S (HomologicalComplex.homologyMap ℓ n).hom := by
  have hb : ∀ (s : S) (i : ℤ), Function.Bijective (fun y : Y'.X i => (s : R) • y) :=
    fun s i => bijective_smul_of_isLocalizedModule (ℓ.f i).hom s
  have hcomm : ∀ (i j : ℤ) (y : Y.X i), ℓ.f j (Y.d i j y) = Y'.d i j (ℓ.f i y) := fun i j y =>
    (congrArg (fun k : Y.X i ⟶ Y'.X j => k y) (ℓ.comm i j)).symm
  have hmap : ∀ z : Y.cycles n, HomologicalComplex.homologyMap ℓ n (Y.homologyπ n z) =
      Y'.homologyπ n (HomologicalComplex.cyclesMap ℓ n z) := fun z =>
    congrArg (fun k : Y.cycles n ⟶ Y'.homology n => k z)
      (HomologicalComplex.homologyπ_naturality ℓ n)
  have hci : ∀ z : Y.cycles n, Y'.iCycles n (HomologicalComplex.cyclesMap ℓ n z) =
      ℓ.f n (Y.iCycles n z) := fun z =>
    congrArg (fun k : Y.cycles n ⟶ Y'.X n => k z) (HomologicalComplex.cyclesMap_i ℓ n)
  have hinj : ∀ (K : CochainComplex (ModuleCat.{v} R) ℤ), Function.Injective (K.iCycles n) :=
    fun K => (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
  have hid : ∀ (K : CochainComplex (ModuleCat.{v} R) ℤ) (z : K.cycles n),
      K.d n (n + 1) (K.iCycles n z) = 0 := fun K z =>
    congrArg (fun k : K.cycles n ⟶ K.X (n + 1) => k z) (K.iCycles_d n (n + 1))
  refine ⟨fun s => ?_, fun x => ?_, fun {x₁ x₂} hx => ?_⟩
  · rw [Module.End.isUnit_iff]
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ hx
      obtain ⟨z₁, rfl⟩ := exists_homologyπ_eq Y' n x₁
      obtain ⟨z₂, rfl⟩ := exists_homologyπ_eq Y' n x₂
      have hx' : Y'.homologyπ n ((s : R) • (z₁ - z₂)) = 0 := by
        rw [map_smul, map_sub, smul_sub, sub_eq_zero]
        exact hx
      rw [homologyπ_eq_zero_iff] at hx'
      obtain ⟨w, hw⟩ := hx'
      obtain ⟨w₀, rfl⟩ := (hb s (n - 1)).2 w
      rw [← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff]
      refine ⟨w₀, (hb s n).1 ?_⟩
      change (s : R) • Y'.d (n - 1) n w₀ = (s : R) • Y'.iCycles n (z₁ - z₂)
      rw [← map_smul, ← map_smul]
      exact hw
    · intro x
      obtain ⟨z, rfl⟩ := exists_homologyπ_eq Y' n x
      obtain ⟨y₀, hy₀⟩ := (hb s n).2 (Y'.iCycles n z)
      have hd : Y'.d n (n + 1) y₀ = 0 := by
        refine (hb s (n + 1)).1 (?_ : (s : R) • Y'.d n (n + 1) y₀ = (s : R) • 0)
        rw [smul_zero, ← map_smul]
        change Y'.d n (n + 1) ((fun y : Y'.X n => (s : R) • y) y₀) = 0
        rw [hy₀]
        exact hid Y' z
      obtain ⟨z₀, hz₀⟩ := exists_cycles_of_d_eq_zero Y' n y₀ hd
      refine ⟨Y'.homologyπ n z₀, ?_⟩
      change (s : R) • Y'.homologyπ n z₀ = Y'.homologyπ n z
      rw [← map_smul]
      congr 1
      apply hinj Y'
      rw [map_smul, hz₀]
      exact hy₀
  · obtain ⟨z, rfl⟩ := exists_homologyπ_eq Y' n x
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S (ℓ.f n).hom (Y'.iCycles n z)
    rw [Submonoid.smul_def] at hms
    change (s : R) • Y'.iCycles n z = ℓ.f n m at hms
    have hdm : (ℓ.f (n + 1)).hom (Y.d n (n + 1) m) = (ℓ.f (n + 1)).hom 0 := by
      rw [map_zero]
      change ℓ.f (n + 1) (Y.d n (n + 1) m) = 0
      rw [hcomm, ← hms, map_smul, hid Y' z, smul_zero]
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := (ℓ.f (n + 1)).hom) hdm
    rw [smul_zero, Submonoid.smul_def] at ht
    obtain ⟨c, hc⟩ := exists_cycles_of_d_eq_zero Y n ((t : R) • m)
      (by rw [map_smul]; exact ht)
    refine ⟨⟨Y.homologyπ n c, t * s⟩, ?_⟩
    rw [Submonoid.smul_def]
    change ((t * s : S) : R) • Y'.homologyπ n z =
      HomologicalComplex.homologyMap ℓ n (Y.homologyπ n c)
    rw [hmap, ← map_smul]
    congr 1
    apply hinj Y'
    rw [map_smul, hci, hc, map_smul, ← hms, Submonoid.coe_mul, mul_smul]
  · obtain ⟨z₁, rfl⟩ := exists_homologyπ_eq Y n x₁
    obtain ⟨z₂, rfl⟩ := exists_homologyπ_eq Y n x₂
    have h0 : HomologicalComplex.homologyMap ℓ n (Y.homologyπ n (z₁ - z₂)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact hx
    rw [homologyMap_eq_zero_iff ℓ n _ (z₁ - z₂) rfl] at h0
    obtain ⟨w, hw⟩ := h0
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S (ℓ.f (n - 1)).hom w
    rw [Submonoid.smul_def] at hms
    change (s : R) • w = ℓ.f (n - 1) m at hms
    have heq : (ℓ.f n).hom ((s : R) • Y.iCycles n (z₁ - z₂)) =
        (ℓ.f n).hom (Y.d (n - 1) n m) := by
      change ℓ.f n ((s : R) • Y.iCycles n (z₁ - z₂)) = ℓ.f n (Y.d (n - 1) n m)
      rw [hcomm, ← hms, map_smul, map_smul, hw]
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := (ℓ.f n).hom) heq
    rw [Submonoid.smul_def, Submonoid.smul_def] at ht
    refine ⟨t * s, ?_⟩
    rw [← sub_eq_zero, ← smul_sub, ← map_sub, Submonoid.smul_def, ← map_smul,
      homologyπ_eq_zero_iff]
    refine ⟨(t : R) • m, ?_⟩
    rw [map_smul, map_smul, ← ht, Submonoid.coe_mul, mul_smul]

end CochainComplex
