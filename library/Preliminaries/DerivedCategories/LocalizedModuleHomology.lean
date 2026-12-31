/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/LocalizedModuleHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison

/-!
# Localization of the cohomology of a complex of modules

## Main results

* `CochainComplex.isLocalizedModule_homologyMap`: if a morphism of complexes of modules is a
  localization in each degree, then so are the maps on cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- An element of a complex of modules with zero differential is a cycle. -/
theorem exists_cycles_of_d_eq_zero (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (x : K.X n) (hx : K.d n (n + 1) x = 0) : ∃ z : K.cycles n, K.iCycles n z = x := by
  let S := ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (K.iCycles_d n (n + 1))
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S
    (K.cyclesIsKernel n (n + 1) (by simp))
  exact (ShortComplex.moduleCat_exact_iff S).mp hS x hx

/-- Every cohomology class of a complex of modules is the class of a cycle. -/
theorem exists_homologyπ_eq (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (x : K.homology n) : ∃ z : K.cycles n, K.homologyπ n z = x :=
  (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance x

end CochainComplex

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- The elements of `S` act bijectively on the localization of a module at `S`. -/
theorem bijective_smul_of_isLocalizedModule {S : Submonoid R} {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M') [IsLocalizedModule S f]
    (s : S) : Function.Bijective (fun y : M' ↦ (s : R) • y) := by
  have := IsLocalizedModule.map_units f s
  rw [Module.End.isUnit_iff] at this
  exact this

variable {S : Submonoid R} {Y Y' : CochainComplex (ModuleCat.{v} R) ℤ}

/-- The inclusion of the cycles of a complex of modules is injective. -/
private lemma iCycles_injective (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    Function.Injective (K.iCycles n) :=
  (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance

/-- The differential of a cycle is zero. -/
private lemma d_iCycles_apply (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (z : K.cycles n) :
    K.d n (n + 1) (K.iCycles n z) = 0 :=
  congrArg (fun k : K.cycles n ⟶ K.X (n + 1) ↦ k z) (K.iCycles_d n (n + 1))

/-- A morphism of complexes commutes with the differentials, on elements. -/
private lemma f_d_apply (ℓ : Y ⟶ Y') (i j : ℤ) (y : Y.X i) :
    ℓ.f j (Y.d i j y) = Y'.d i j (ℓ.f i y) :=
  (congrArg (fun k : Y.X i ⟶ Y'.X j ↦ k y) (ℓ.comm i j)).symm

open CochainComplex.KFlat in
/-- If `r` acts bijectively on the terms of a complex, then it acts bijectively on the
cohomology. -/
private lemma bijective_smul_homology (K : CochainComplex (ModuleCat.{v} R) ℤ) (r : R)
    (hr : ∀ i : ℤ, Function.Bijective (fun y : K.X i ↦ r • y)) (n : ℤ) :
    Function.Bijective (fun x : K.homology n ↦ r • x) := by
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z₁, rfl⟩ := exists_homologyπ_eq K n x₁
    obtain ⟨z₂, rfl⟩ := exists_homologyπ_eq K n x₂
    have hx' : K.homologyπ n (r • (z₁ - z₂)) = 0 := by
      rw [map_smul, map_sub, smul_sub, sub_eq_zero]
      exact hx
    obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff K n _).1 hx'
    obtain ⟨w₀, rfl⟩ := (hr (n - 1)).2 w
    rw [← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff]
    refine ⟨w₀, (hr n).1 ?_⟩
    dsimp only at hw ⊢
    rwa [← map_smul, ← map_smul]
  · obtain ⟨z, rfl⟩ := exists_homologyπ_eq K n x
    obtain ⟨y, hy⟩ := (hr n).2 (K.iCycles n z)
    dsimp only at hy
    have hd : K.d n (n + 1) y = 0 := by
      refine (hr (n + 1)).1 ?_
      dsimp only
      rw [smul_zero, ← map_smul, hy, d_iCycles_apply]
    obtain ⟨z₀, hz₀⟩ := exists_cycles_of_d_eq_zero K n y hd
    refine ⟨K.homologyπ n z₀, ?_⟩
    dsimp only
    rw [← map_smul]
    exact congrArg _ (iCycles_injective K n (by rw [map_smul, hz₀, hy]))

/-- Every cohomology class of the localization of a complex is a fraction. -/
private lemma exists_smul_eq_homologyMap (ℓ : Y ⟶ Y') (h : ∀ i, IsLocalizedModule S (ℓ.f i).hom)
    (n : ℤ) (x : Y'.homology n) :
    ∃ (y : Y.homology n) (s : S), (s : R) • x = HomologicalComplex.homologyMap ℓ n y := by
  obtain ⟨z, rfl⟩ := exists_homologyπ_eq Y' n x
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S (ℓ.f n).hom (Y'.iCycles n z)
  replace hms : (s : R) • Y'.iCycles n z = ℓ.f n m := hms
  have hdm : (ℓ.f (n + 1)).hom (Y.d n (n + 1) m) = (ℓ.f (n + 1)).hom 0 := by
    rw [map_zero]
    exact (f_d_apply ℓ n (n + 1) m).trans (by rw [← hms, map_smul, d_iCycles_apply, smul_zero])
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := (ℓ.f (n + 1)).hom) hdm
  rw [smul_zero, Submonoid.smul_def] at ht
  obtain ⟨c, hc⟩ := exists_cycles_of_d_eq_zero Y n ((t : R) • m) (by rw [map_smul]; exact ht)
  refine ⟨Y.homologyπ n c, t * s, ?_⟩
  have hπ : HomologicalComplex.homologyMap ℓ n (Y.homologyπ n c) =
      Y'.homologyπ n (HomologicalComplex.cyclesMap ℓ n c) :=
    congrArg (fun k : Y.cycles n ⟶ Y'.homology n ↦ k c)
      (HomologicalComplex.homologyπ_naturality ℓ n)
  have hi : Y'.iCycles n (HomologicalComplex.cyclesMap ℓ n c) = ℓ.f n (Y.iCycles n c) :=
    congrArg (fun k : Y.cycles n ⟶ Y'.X n ↦ k c) (HomologicalComplex.cyclesMap_i ℓ n)
  rw [hπ, ← map_smul]
  refine congrArg _ (iCycles_injective Y' n ?_)
  rw [map_smul, hi, hc, map_smul, ← hms, Submonoid.coe_mul, mul_smul]

open CochainComplex.KFlat in
/-- A cohomology class that is zero in the localization of a complex is annihilated by an element
of `S`. -/
private lemma exists_smul_homologyπ_eq_zero (ℓ : Y ⟶ Y')
    (h : ∀ i, IsLocalizedModule S (ℓ.f i).hom) (n : ℤ) (z : Y.cycles n)
    (hz : HomologicalComplex.homologyMap ℓ n (Y.homologyπ n z) = 0) :
    ∃ s : S, (s : R) • Y.homologyπ n z = 0 := by
  obtain ⟨w, hw⟩ := (homologyMap_eq_zero_iff ℓ n _ z rfl).1 hz
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S (ℓ.f (n - 1)).hom w
  replace hms : (s : R) • w = ℓ.f (n - 1) m := hms
  have heq : (ℓ.f n).hom ((s : R) • Y.iCycles n z) = (ℓ.f n).hom (Y.d (n - 1) n m) := by
    refine Eq.trans ?_ (f_d_apply ℓ (n - 1) n m).symm
    rw [← hms, map_smul, map_smul, hw]
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := (ℓ.f n).hom) heq
  rw [Submonoid.smul_def, Submonoid.smul_def] at ht
  refine ⟨t * s, ?_⟩
  rw [← map_smul, homologyπ_eq_zero_iff]
  exact ⟨(t : R) • m, by rw [map_smul, map_smul, ← ht, Submonoid.coe_mul, mul_smul]⟩

/-- Let `ℓ` be a morphism of complexes of `R`-modules that is a localization at `S` in each degree.
Then the maps of `ℓ` on cohomology are localizations at `S`. -/
theorem isLocalizedModule_homologyMap (S : Submonoid R)
    {Y Y' : CochainComplex (ModuleCat.{v} R) ℤ} (ℓ : Y ⟶ Y')
    (h : ∀ i, IsLocalizedModule S (ℓ.f i).hom) (n : ℤ) :
    IsLocalizedModule S (HomologicalComplex.homologyMap ℓ n).hom where
  map_units s := (Module.End.isUnit_iff _).2 <| bijective_smul_homology Y' s
    (fun i ↦ bijective_smul_of_isLocalizedModule (ℓ.f i).hom s) n
  surj x := by
    obtain ⟨y, s, hs⟩ := exists_smul_eq_homologyMap ℓ h n x
    exact ⟨⟨y, s⟩, hs⟩
  exists_of_eq {x₁ x₂} hx := by
    obtain ⟨z₁, rfl⟩ := exists_homologyπ_eq Y n x₁
    obtain ⟨z₂, rfl⟩ := exists_homologyπ_eq Y n x₂
    obtain ⟨s, hs⟩ := exists_smul_homologyπ_eq_zero ℓ h n (z₁ - z₂)
      (by rw [map_sub, map_sub, sub_eq_zero]; exact hx)
    rw [map_sub, smul_sub, sub_eq_zero] at hs
    exact ⟨s, hs⟩

end CochainComplex
