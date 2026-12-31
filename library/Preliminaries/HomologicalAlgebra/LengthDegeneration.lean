/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/LengthDegeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Length
public import Preliminaries.HomologicalAlgebra.AbutsTo
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Lengths along a spectral sequence of modules

## Main results

* `CategoryTheory.Subobject.moduleCat_length_eq_sum_of_filtration`: the length of a module with a
  finite filtration is the sum of the lengths of the graded pieces.
* `CategoryTheory.SpectralSequence.length_abutment_eq_sum_pageInfinity`: the length of the
  abutment is the sum of the lengths of the infinity page.
* `CategoryTheory.SpectralSequence.length_abutment_le_sum`: it is at most the sum of the lengths
  of the terms of a page.
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{v} R))

/-- The length of modules is additive on short exact sequences. -/
@[ega "0 11.10.2" "special case"]
lemma moduleCat_length_eq_add_of_shortExact (hS : S.ShortExact) :
    Module.length R S.X₂ = Module.length R S.X₁ + Module.length R S.X₃ :=
  Module.length_eq_add_of_exact S.f.hom S.g.hom hS.moduleCat_injective_f
    hS.moduleCat_surjective_g ((ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)

/-- The length of the cycles of a short complex is the sum of the lengths of the boundaries and of
the homology. -/
lemma moduleCat_length_cycles_eq :
    Module.length R S.cycles =
      Module.length R (LinearMap.range S.toCycles.hom) + Module.length R S.homology := by
  have hex : (ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ S.homologyIsCokernel
  refine Module.length_eq_add_of_exact (LinearMap.range S.toCycles.hom).subtype S.homologyπ.hom
    (Submodule.subtype_injective _) ?_ ?_
  · exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  · rw [LinearMap.exact_iff, Submodule.range_subtype]
    exact hex.moduleCat_range_eq_ker.symm

/-- The length of the middle term of a short complex is the sum of the lengths of the cycles and
of the image of the second map. -/
lemma moduleCat_length_X₂_eq_cycles :
    Module.length R S.X₂ =
      Module.length R S.cycles + Module.length R (LinearMap.range S.g.hom) := by
  have hex : (ShortComplex.mk S.iCycles S.g S.iCycles_g).Exact :=
    ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel
  refine Module.length_eq_add_of_exact S.iCycles.hom S.g.hom.rangeRestrict
    ((ModuleCat.mono_iff_injective _).1 inferInstance) (LinearMap.surjective_rangeRestrict _) ?_
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
  exact hex.moduleCat_range_eq_ker.symm

/-- The length of the middle term of a short complex is the sum of the lengths of the images of
the two maps and of the homology. -/
lemma moduleCat_length_X₂_eq :
    Module.length R S.X₂ =
      Module.length R (LinearMap.range S.toCycles.hom) + Module.length R S.homology +
        Module.length R (LinearMap.range S.g.hom) := by
  rw [moduleCat_length_X₂_eq_cycles, moduleCat_length_cycles_eq]

/-- The length of the homology of a short complex is at most that of the middle term. -/
lemma moduleCat_length_homology_le :
    Module.length R S.homology ≤ Module.length R S.X₂ := by
  rw [moduleCat_length_X₂_eq]
  exact le_add_right le_add_self

end CategoryTheory.ShortComplex

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- Isomorphic modules have the same length. -/
lemma _root_.CategoryTheory.Iso.moduleCat_length_eq {M N : ModuleCat.{v} R} (e : M ≅ N) :
    Module.length R M = Module.length R N :=
  e.toLinearEquiv.length_eq

/-- A module has length zero if and only if it is zero. -/
lemma length_eq_zero_iff_isZero (M : ModuleCat.{v} R) :
    Module.length R M = 0 ↔ IsZero M := by
  rw [Module.length_eq_zero_iff, ModuleCat.isZero_iff_subsingleton]

/-- A module whose length is at most that of a zero module is zero. -/
private lemma isZero_of_length_le {M N : ModuleCat.{v} R}
    (h : Module.length R M ≤ Module.length R N) (hN : IsZero N) : IsZero M :=
  (length_eq_zero_iff_isZero M).1 (le_zero_iff.1 (h.trans ((length_eq_zero_iff_isZero N).2 hN).le))

end ModuleCat

namespace CategoryTheory.Subobject

variable {R : Type u} [CommRing R] {M : ModuleCat.{v} R}

/-- For submodules `X ≤ Y`, the length of `Y` is the sum of the lengths of `X` and `Y/X`. -/
lemma moduleCat_length_eq_add_length_cokernel (X Y : Subobject M) (h : X ≤ Y) :
    Module.length R (Y : ModuleCat.{v} R) =
      Module.length R (X : ModuleCat.{v} R) +
        Module.length R (cokernel (C := ModuleCat.{v} R) (ofLE X Y h)) :=
  ShortComplex.moduleCat_length_eq_add_of_shortExact
    (ShortComplex.mk (ofLE X Y h) (cokernel.π _) (cokernel.condition _))
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

/-- The zero submodule has length zero. -/
lemma moduleCat_length_eq_zero_of_eq_bot (X : Subobject M) (h : X = ⊥) :
    Module.length R (X : ModuleCat.{v} R) = 0 := by
  rw [ModuleCat.length_eq_zero_iff_isZero]
  exact IsZero.of_iso (isZero_zero _) (isoOfEq _ _ h ≪≫ botCoeIsoZero)

/-- The submodule `⊤` of `M` has the length of `M`. -/
lemma moduleCat_length_eq_of_eq_top (X : Subobject M) (h : X = ⊤) :
    Module.length R (X : ModuleCat.{v} R) = Module.length R M :=
  CategoryTheory.Iso.moduleCat_length_eq
    (isoOfEq _ _ (h.trans (top_eq_id M)) ≪≫ underlyingIso (𝟙 M))

variable (F : ℤ → Subobject M) (hF : Antitone F)
include hF

/-- For a decreasing filtration, the length of `F a` is the sum of the lengths of
`F (a + i) / F (a + i + 1)` for `i < k` and of `F (a + k)`. -/
lemma moduleCat_length_eq_sum_cokernel (a : ℤ) (k : ℕ) :
    Module.length R (F a : ModuleCat.{v} R) =
      (∑ i ∈ Finset.range k, Module.length R
        (cokernel (C := ModuleCat.{v} R) (ofLE (F (a + i + 1)) (F (a + i)) (hF (by lia))))) +
        Module.length R (F (a + k) : ModuleCat.{v} R) := by
  induction k with
  | zero =>
    have e : a + ((0 : ℕ) : ℤ) = a := by lia
    rw [e]
    simp
  | succ k ih =>
    have e : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
    rw [ih, Finset.sum_range_succ, e,
      moduleCat_length_eq_add_length_cokernel (F (a + k + 1)) (F (a + k)) (hF (by lia))]
    ac_rfl

/-- If `F` is a decreasing filtration of `M` with `F a = ⊤` and `F b = ⊥`, then the length of `M`
is the sum of the lengths of `F p / F (p + 1)` for `p` in a finite set that contains `[a, b)`. -/
lemma moduleCat_length_eq_sum_of_filtration (a b : ℤ) (hab : a ≤ b) (ha : F a = ⊤)
    (hb : F b = ⊥) (s : Finset ℤ) (hs : ∀ p, a ≤ p → p < b → p ∈ s) :
    Module.length R M =
      ∑ p ∈ s, Module.length R
        (cokernel (C := ModuleCat.{v} R) (ofLE (F (p + 1)) (F p) (hF (by lia)))) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by lia⟩
  rw [← moduleCat_length_eq_of_eq_top (F a) ha, moduleCat_length_eq_sum_cokernel F hF a k,
    moduleCat_length_eq_zero_of_eq_bot _ hb, add_zero]
  let g : ℤ → ℕ∞ := fun p ↦
    Module.length R (cokernel (C := ModuleCat.{v} R) (ofLE (F (p + 1)) (F p) (hF (by lia))))
  change ∑ i ∈ Finset.range k, g (a + i) = ∑ p ∈ s, g p
  rw [← Finset.sum_image (s := Finset.range k) (g := fun i : ℕ ↦ a + (i : ℤ)) (f := g)
    (fun i _ j _ hij ↦ by simpa using hij)]
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    exact hs _ (by lia) (by simpa using hi)
  · intro p _ hp
    have hout : p < a ∨ a + k ≤ p := by
      by_contra hcon
      refine hp (Finset.mem_image.2 ⟨(p - a).toNat, ?_, ?_⟩) <;> simp <;> lia
    rcases hout with hlt | hge
    · have h1 : F (p + 1) = ⊤ := top_le_iff.1 (ha ▸ hF (by lia))
      have h2 : F p = ⊤ := top_le_iff.1 (ha ▸ hF (by lia))
      have : IsIso (ofLE (F (p + 1)) (F p) (hF (by lia))) := by
        have e : F (p + 1) = F p := h1.trans h2.symm
        refine ⟨ofLE _ _ e.ge, ?_, ?_⟩ <;> simp [ofLE_comp_ofLE, ofLE_refl]
      exact (ModuleCat.length_eq_zero_iff_isZero _).2 (isZero_cokernel_of_epi _)
    · refine le_antisymm ?_ zero_le
      calc g p ≤ Module.length R (F p : ModuleCat.{v} R) :=
            Module.length_le_of_surjective
              (cokernel.π (C := ModuleCat.{v} R) (ofLE (F (p + 1)) (F p) (hF (by lia)))).hom
              ((ModuleCat.epi_iff_surjective _).1 inferInstance)
        _ = 0 := moduleCat_length_eq_zero_of_eq_bot _ (le_bot_iff.1 (hb ▸ hF hge))

end CategoryTheory.Subobject

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c)

/-- The length of the homology of a complex is at most that of the term in the same degree. -/
lemma moduleCat_length_homology_le (i : ι) :
    Module.length R (K.homology i) ≤ Module.length R (K.X i) :=
  (K.sc i).moduleCat_length_homology_le

end HomologicalComplex

namespace CategoryTheory.SpectralSequence

variable {R : Type u} [CommRing R] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence (ModuleCat.{v} R) c r₀)

/-- The length of a term of a spectral sequence of modules does not grow from a page to the next. -/
lemma length_page_succ_le (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) (pq : κ) :
    Module.length R ((E.page r' (by lia)).X pq) ≤ Module.length R ((E.page r hr).X pq) := by
  rw [← CategoryTheory.Iso.moduleCat_length_eq (E.iso r r' pq hrr' hr)]
  exact (E.page r hr).moduleCat_length_homology_le pq

/-- The length of a term of a spectral sequence of modules decreases with the page. -/
lemma length_page_le (pq : κ) (r r' : ℤ) (hrr' : r ≤ r') (hr : r₀ ≤ r) :
    Module.length R ((E.page r' (by lia)).X pq) ≤ Module.length R ((E.page r hr).X pq) := by
  induction r', hrr' using Int.leInduction with
  | base => exact le_rfl
  | succ r' hr' ih => exact (E.length_page_succ_le r' (r' + 1) rfl (by lia) pq).trans ih

/-- The length of a term of the infinity page is at most that of the term of any page. -/
lemma length_pageInfinity_le (pq : κ) [E.HasPageInfinityAt pq] (r : ℤ) (hr : r₀ ≤ r) :
    Module.length R (E.pageInfinity pq) ≤ Module.length R ((E.page r hr).X pq) := by
  have : E.HasEdgeMonoAtFrom pq (max r (E.rMin pq)) :=
    ⟨(E.rToMin_LE_rMin pq).trans (le_max_right _ _)⟩
  have : E.HasEdgeEpiAtFrom pq (max r (E.rMin pq)) :=
    ⟨(E.rFromMin_LE_rMin pq).trans (le_max_right _ _)⟩
  rw [CategoryTheory.Iso.moduleCat_length_eq (E.pageInfinityIso pq (max r (E.rMin pq)))]
  exact E.length_page_le pq r _ (le_max_left _ _) hr

end CategoryTheory.SpectralSequence

namespace CategoryTheory.SpectralSequence

variable {R : Type u} [CommRing R] {r₀ : ℤ}
  {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀} {H : ℤ → ModuleCat.{v} R}

/-- If `E` abuts to `H`, then the length of `H^n` is the sum of the lengths of `E_∞^{p,n-p}` for
`p` in a finite set outside which these terms are zero. -/
theorem length_abutment_eq_sum_pageInfinity (hE : AbutsTo E H) (n : ℤ) (s : Finset ℤ)
    (hs : ∀ p ∉ s, IsZero (E.pageInfinity (p, n - p))) :
    Module.length R (H n) = ∑ p ∈ s, Module.length R (E.pageInfinity (p, n - p)) := by
  classical
  obtain ⟨-, F, hF, hbounds, hgr⟩ := hE
  obtain ⟨a, b, hab, ha, hb⟩ := hbounds n
  have key : ∀ (m : ℤ) (_ : m = n) (p : ℤ),
      Module.length R (cokernel (C := ModuleCat.{v} R)
        (Subobject.ofLE (F m (p + 1)) (F m p) (hF m (by lia)))) =
      Module.length R (cokernel (C := ModuleCat.{v} R)
        (Subobject.ofLE (F n (p + 1)) (F n p) (hF n (by lia)))) := by
    rintro m rfl p
    rfl
  have hgr' : ∀ p : ℤ, Module.length R (E.pageInfinity (p, n - p)) =
      Module.length R (cokernel (C := ModuleCat.{v} R)
        (Subobject.ofLE (F n (p + 1)) (F n p) (hF n (by lia)))) := fun p ↦
    (CategoryTheory.Iso.moduleCat_length_eq (hgr p (n - p)).some).trans (key _ (by lia) p)
  rw [Subobject.moduleCat_length_eq_sum_of_filtration (F n) (hF n) a b hab ha hb
    (s ∪ Finset.Ico a b) (fun p hp hp' ↦ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hp, hp'⟩))]
  simp_rw [← hgr']
  refine (Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ ?_).symm
  exact (ModuleCat.length_eq_zero_iff_isZero _).2 (hs p hp)

/-- If `E` abuts to `H`, then the length of `H^n` is at most the sum of the lengths of
`E_r^{p,n-p}` for `p` in a finite set outside which these terms are zero. -/
@[ega "0 11.1.8" "special case"]
theorem length_abutment_le_sum (hE : AbutsTo E H) (n r : ℤ) (hr : r₀ ≤ r) (s : Finset ℤ)
    (hs : ∀ p ∉ s, IsZero ((E.page r hr).X (p, n - p))) :
    Module.length R (H n) ≤ ∑ p ∈ s, Module.length R ((E.page r hr).X (p, n - p)) := by
  have := hE.1
  have hs' : ∀ p ∉ s, IsZero (E.pageInfinity (p, n - p)) := fun p hp ↦
    ModuleCat.isZero_of_length_le (E.length_pageInfinity_le _ r hr) (hs p hp)
  rw [length_abutment_eq_sum_pageInfinity hE n s hs']
  exact Finset.sum_le_sum fun p _ ↦ E.length_pageInfinity_le _ r hr

end CategoryTheory.SpectralSequence
