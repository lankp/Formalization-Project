/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Colimits
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorsTriangle
public import Preliminaries.DerivedCategories.PostnikovSystems
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Filtration
public import Preliminaries.DerivedCategories.Modules.SubcomplexLocalizing

/-!
# Complexes of modules with cohomology killed by an ideal

Let `R` be a Noetherian ring, `J` an ideal and `K` a bounded complex of finitely generated
`R`-modules whose cohomology is killed by `J`.  Then `K` is quasi-isomorphic to a bounded complex
of finitely generated modules over `R ⧸ J ^ n` for some `n`: a quotient of `K`.

For integers `m i` that increase fast enough, the submodules
`D i = J ^ m i • K i + d (J ^ m (i - 1) • K (i - 1))` form a subcomplex, which is acyclic by the
Artin–Rees lemma, and `K ⧸ D` is the quotient.

## Main definitions

* `DCAG.SubcomplexEnlargement.toQuotient`: the projection `M ⟶ M / N` for a subcomplex `N` of a
  complex of modules `M`.
* `CochainComplex.adicSubcomplex`: the subcomplex `D` above.

## Main results

* `DCAG.SubcomplexEnlargement.quasiIso_toQuotient`: the projection to the quotient by an acyclic
  subcomplex is a quasi-isomorphism.
* `CochainComplex.exists_quasiIso_isTorsionBySet_pow`: the quasi-isomorphism with a complex of
  modules over `R ⧸ J ^ n`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.SubcomplexEnlargement

variable {R : Type u} [Ring R] {M : CochainComplex (ModuleCat.{u} R) ℤ} (N : SubcomplexFamily M)

/-- The projection `M ⟶ M / N` for a subcomplex `N` of a complex of modules `M`. -/
noncomputable def toQuotient : M ⟶ subquotient N (.top M) fun _ ↦ le_top :=
  (SubcomplexFamily.topIso M).inv ≫ (subquotientShortComplex N (.top M) fun _ ↦ le_top).g

/-- The projection to the quotient complex is surjective in each degree. -/
theorem surjective_toQuotient_f (i : ℤ) : Function.Surjective ((toQuotient N).f i) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨x.1, rfl⟩

/-- The projection to the quotient by an acyclic subcomplex is a quasi-isomorphism: it is enough
that every cocycle of the subcomplex is the image of an element of it. -/
theorem quasiIso_toQuotient
    (h : ∀ i, ∀ x ∈ N.1 i, M.d i (i + 1) x = 0 → ∃ y ∈ N.1 (i - 1), M.d (i - 1) i y = x) :
    QuasiIso (toQuotient N) := by
  have hS := shortExact_subquotientShortComplex N (.top M) fun _ ↦ le_top
  have hac (i : ℤ) : IsZero (N.toComplex.homology i) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, hy, hyx⟩ := h i x.1 x.2 (congrArg Subtype.val hx)
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have : QuasiIso (subquotientShortComplex N (.top M) fun _ ↦ le_top).g := by
    refine ⟨fun i ↦ (quasiIsoAt_iff_isIso_homologyMap _ i).2 ?_⟩
    have h₁ := (hS.homology_exact₂ i).mono_g ((hac i).eq_of_src _ _)
    have h₂ := (hS.homology_exact₃ i (i + 1) (by simp)).epi_f ((hac (i + 1)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  exact (quasiIso_iff_comp_left (SubcomplexFamily.topIso M).inv _).2 this

end DCAG.SubcomplexEnlargement

namespace CochainComplex

open DCAG.SubcomplexEnlargement

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ)

variable [IsNoetherianRing R] (J : Ideal R)

/-- The submodules `J ^ m i • K i + d (J ^ m (i - 1) • K (i - 1))` of a complex `K`. -/
def adicSubmodule (m : ℤ → ℕ) (i : ℤ) : Submodule R (K.X i) :=
  J ^ m i • ⊤ ⊔ (J ^ m (i - 1) • ⊤ : Submodule R (K.X (i - 1))).map (K.d (i - 1) i).hom

omit [IsNoetherianRing R] in
/-- The differential preserves the submodules `adicSubmodule`. -/
theorem adicSubmodule_le_comap (m : ℤ → ℕ) (i j : ℤ) :
    K.adicSubmodule J m i ≤ (K.adicSubmodule J m j).comap (K.d i j).hom := by
  by_cases hij : i + 1 = j
  · obtain rfl : i = j - 1 := by lia
    refine sup_le (fun x hx ↦ ?_) ?_
    · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)
    · rintro _ ⟨x, -, rfl⟩
      have : K.d (j - 1) j (K.d (j - 1 - 1) (j - 1) x) = 0 := by
        simp [← ModuleCat.comp_apply]
      exact Submodule.mem_comap.2 (this ▸ Submodule.zero_mem _)
  · intro x _
    rw [Submodule.mem_comap, K.shape i j hij]
    exact Submodule.zero_mem _

/-- The subcomplex of `K` with the terms `J ^ m i • K i + d (J ^ m (i - 1) • K (i - 1))`. -/
def adicSubcomplex (m : ℤ → ℕ) : SubcomplexFamily K :=
  ⟨K.adicSubmodule J m, fun i j _ hx ↦ K.adicSubmodule_le_comap J m i j hx⟩

omit [IsNoetherianRing R] in
private theorem exists_mem_pow_smul_top_d_eq
    (hJ : ∀ i, ∀ r ∈ J, ∀ x : K.X i, K.d i (i + 1) x = 0 → ∃ y, K.d (i - 1) i y = r • x)
    {i : ℤ} {k : ℕ} {u : K.X i} (hmem : u ∈ J ^ (k + 1) • LinearMap.ker (K.d i (i + 1)).hom) :
    ∃ w ∈ (J ^ k • ⊤ : Submodule R (K.X (i - 1))), K.d (i - 1) i w = u := by
  -- `J • ker d` lies in the image of `d`
  have hker : J • LinearMap.ker (K.d i (i + 1)).hom ≤
      (⊤ : Submodule R _).map (K.d (i - 1) i).hom :=
    Submodule.smul_le.2 fun r hr z hz ↦
      have ⟨y, hy⟩ := hJ i r hr z hz
      ⟨y, trivial, hy⟩
  rw [pow_succ, Submodule.mul_smul] at hmem
  have hmem' := Submodule.smul_mono (le_refl (J ^ k)) hker hmem
  rw [← Submodule.map_smul''] at hmem'
  obtain ⟨w, hw, rfl⟩ := hmem'
  exact ⟨w, hw, rfl⟩

omit [IsNoetherianRing R] in
/-- The Artin–Rees argument: a cocycle in a term of the subcomplex is the boundary of an element of
the subcomplex, if the exponents grow by more than the Artin–Rees constant `c`. -/
private theorem exists_mem_adicSubmodule_d_eq
    (hJ : ∀ i, ∀ r ∈ J, ∀ x : K.X i, K.d i (i + 1) x = 0 → ∃ y, K.d (i - 1) i y = r • x)
    {m : ℤ → ℕ} {i : ℤ} {c : ℕ} (hc : ∀ n ≥ c, J ^ n • ⊤ ⊓ LinearMap.ker (K.d i (i + 1)).hom =
      J ^ (n - c) • (J ^ c • ⊤ ⊓ LinearMap.ker (K.d i (i + 1)).hom))
    (hm : m i = m (i - 1) + (c + 1)) {x : K.X i} (hx : x ∈ K.adicSubmodule J m i)
    (hdx : K.d i (i + 1) x = 0) : ∃ y ∈ K.adicSubmodule J m (i - 1), K.d (i - 1) i y = x := by
  obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 (hx : x ∈ K.adicSubmodule J m i)
  -- `u` is a cocycle in `J ^ m i • K i`, so it lies in `J ^ (m (i - 1) + 1) • ker d`
  have hdv : K.d i (i + 1) (K.d (i - 1) i v) = 0 := congr($(K.d_comp_d (i - 1) i (i + 1)) v)
  have hdu : K.d i (i + 1) u = 0 := by
    rw [map_add] at hdx
    exact (add_zero _).symm.trans ((congrArg _ hdv.symm).trans hdx)
  have hmem : u ∈ J ^ (m (i - 1) + 1) • LinearMap.ker (K.d i (i + 1)).hom := by
    have h : u ∈ J ^ m i • ⊤ ⊓ LinearMap.ker (K.d i (i + 1)).hom := ⟨hu, hdu⟩
    rw [hc (m i) (by lia),
      show m i - c = m (i - 1) + 1 by lia] at h
    exact Submodule.smul_mono le_rfl inf_le_right h
  obtain ⟨w, hw, rfl⟩ := K.exists_mem_pow_smul_top_d_eq J hJ hmem
  exact ⟨w + v, Submodule.mem_sup_left (add_mem hw hv), map_add _ _ _⟩

/-- **A bounded complex of finitely generated modules over a Noetherian ring whose cohomology is
killed by an ideal `J` is quasi-isomorphic to a quotient complex killed by a power of `J`**, by the
Artin–Rees lemma. -/
theorem exists_quasiIso_isTorsionBySet_pow (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    [∀ i, Module.Finite R (K.X i)]
    (hJ : ∀ i, ∀ r ∈ J, ∀ x : K.X i, K.d i (i + 1) x = 0 → ∃ y, K.d (i - 1) i y = r • x) :
    ∃ (L : CochainComplex (ModuleCat.{u} R) ℤ) (π : K ⟶ L) (n : ℕ),
      QuasiIso π ∧ (∀ i, Function.Surjective (π.f i)) ∧
        ∀ i, Module.IsTorsionBySet R (L.X i) (J ^ n : Ideal R) := by
  have hzero (i : ℤ) (hi : i < a ∨ b < i) (x : K.X i) : x = 0 := by
    have h : IsZero (K.X i) := hi.elim
      (fun h ↦ K.isZero_of_isStrictlyGE a i h) (fun h ↦ K.isZero_of_isStrictlyLE b i h)
    have := ModuleCat.subsingleton_of_isZero h
    exact Subsingleton.elim _ _
  choose c hc using fun i ↦ J.exists_pow_inf_eq_pow_smul (LinearMap.ker (K.d i (i + 1)).hom)
  let m (i : ℤ) : ℕ := ∑ j ∈ Finset.Icc a i, (c j + 1)
  have hm (i : ℤ) (hi : a ≤ i) : m i = m (i - 1) + (c i + 1) := by
    simp only [m]
    rw [← Finset.insert_Icc_pred_right_eq_Icc hi, Finset.sum_insert (by simp), add_comm,
      Order.pred_eq_sub_one]
  have hle (i : ℤ) (hi : i ≤ b) : m i ≤ m b :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hi)
  refine ⟨_, toQuotient (K.adicSubcomplex J m), m b,
    quasiIso_toQuotient (K.adicSubcomplex J m) fun i x hx hdx ↦ ?_, surjective_toQuotient_f _,
    fun i ↦ ?_⟩
  · rcases lt_or_ge i a with hi | hi
    · exact ⟨0, zero_mem _, (map_zero _).trans (hzero i (.inl hi) x).symm⟩
    exact K.exists_mem_adicSubmodule_d_eq J hJ (hc i) (hm i hi) hx hdx
  · intro y ⟨r, hr⟩
    obtain ⟨x, rfl⟩ := surjective_toQuotient_f (K.adicSubcomplex J m) i y
    refine ((toQuotient (K.adicSubcomplex J m)).f i).hom.map_smul r x |>.symm.trans ?_
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rcases le_or_gt i b with hi | hi
    · exact Submodule.mem_sup_left (Submodule.smul_mem_smul
        (Ideal.pow_le_pow_right (hle i hi) hr) trivial)
    · have hx : r • x = 0 := hzero i (.inr hi) _
      exact (congrArg (· ∈ K.adicSubmodule J m i) hx).mpr (zero_mem _)

end CochainComplex
