/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/PageInfinity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Subobject.CokernelComparisons
public import Preliminaries.Categories.Subobject.CokernelOfLE
public import Preliminaries.HomologicalAlgebra.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Canonical

/-!
# The infinity page of the spectral sequence of a filtered complex

Let `K` be a filtered complex such that, for every `n`, `H^n(F^pK)` is zero for large `p` and
`H^n(F^pK) ⟶ H^n(K)` is an isomorphism for small `p`.

## Main results

* `CochainComplex.Filtered.hasPageInfinityAt_of_eventually`: the spectral sequence of `K` has an
  infinity page.
* `CochainComplex.Filtered.nonempty_pageInfinityIso_inducedFiltrationStep`:
  `E_∞^{p,q} ≅ F^pH^n(K) / F^{p+1}H^n(K)` for `n = p + q`.
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace CochainComplex.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If, for every `n`, `H^n(F^pK)` is zero for large `p` and `H^n(F^pK) ⟶ H^n(K)` is an
isomorphism for small `p`, then the first page has only finitely many nonzero terms in each total
degree. -/
theorem finite_not_isZero_page_one (K : Filtered C)
    (hzero : ∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
      IsZero ((K.filtration.obj (op p)).homology n))
    (hiso : ∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
      IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))
    (n : ℤ) :
    {p : ℤ | ¬ IsZero (((spectralSequenceFunctor.obj K).page 1 (by lia)).X (p, n - p))}.Finite :=
  (CochainComplex.isBounded_and_converges_of_eventually_isZero_of_eventually_isIso K
    (filtrationSubobject K) (fun _ _ ↦ rfl)
    (FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K)) (fun _ _ _ ↦ rfl)
    (FilteredComplexSpectralSequence.boundaries K.X (filtrationSubobject K)) (fun _ _ _ ↦ rfl)
    K.inducedFiltrationStep (fun _ _ ↦ rfl) (spectralSequenceFunctor.obj K)
    (exists_pageIso_d K).choose hzero hiso).1 n

/-- If, for every `n`, `H^n(F^pK)` is zero for large `p` and `H^n(F^pK) ⟶ H^n(K)` is an
isomorphism for small `p`, then the spectral sequence of `K` has an infinity page. -/
theorem hasPageInfinityAt_of_eventually (K : Filtered C)
    (hzero : ∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
      IsZero ((K.filtration.obj (op p)).homology n))
    (hiso : ∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
      IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))
    (pq : ℤ × ℤ) :
    (spectralSequenceFunctor.obj K).HasPageInfinityAt pq :=
  SpectralSequence.hasPageInfinityAt_of_finite_page _ 1 (by lia)
    (finite_not_isZero_page_one K hzero hiso) pq

open FilteredComplexSpectralSequence in
/-- If `F^{p+r} K` injects on `H^{n+1}` and `F^{p-r+1} K` injects on `H^n`, then
`Z_r = Ker(d) ∩ F^p K^n + D_r ∩ Z_r` and
`Ker(d) ∩ D_r ∩ Z_r = Ker(d) ∩ F^{p+1} K^n + Im(d) ∩ F^p K^n`. -/
private lemma cycles_le_and_kernelSubobject_inf_eq (K : Filtered C) {p n r : ℤ} (hr : 1 ≤ r)
    [Mono (HomologicalComplex.homologyMap (K.filtration.ι.app (op (p + r))) (n + 1))]
    [Mono (HomologicalComplex.homologyMap (K.filtration.ι.app (op (p - r + 1))) n)] :
    let Z := cycles K.X (filtrationSubobject K) r p n
    let D := boundaries K.X (filtrationSubobject K) r p n
    kernelSubobject (K.X.d n (n + 1)) ⊓ filtrationSubobject K p n ≤ Z ∧
      Z ≤ kernelSubobject (K.X.d n (n + 1)) ⊓ filtrationSubobject K p n ⊔ D ⊓ Z ∧
      kernelSubobject (K.X.d n (n + 1)) ⊓ (D ⊓ Z) =
        kernelSubobject (K.X.d n (n + 1)) ⊓ filtrationSubobject K (p + 1) n ⊔
          imageSubobject (K.X.d (n - 1) n) ⊓ filtrationSubobject K p n := by
  intro Z D
  set F := filtrationSubobject K
  have hF : F (p + 1) n ≤ F p n := filtrationSubobject_antitone K p (p + 1) n (by lia)
  have hIK : imageSubobject (K.X.d (n - 1) n) ≤ kernelSubobject (K.X.d n (n + 1)) :=
    image_le_kernel _ _ (K.X.d_comp_d _ _ _)
  have hKZ : kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ≤ Z :=
    le_inf inf_le_right (inf_le_left.trans (Subobject.kernelSubobject_le_pullback _ _))
  have hIZ := (inf_le_inf_right (F p n) hIK).trans hKZ
  have hD : D = imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n ⊓ Z := by
    have h₁ : cycles K.X F (r - 1) (p + 1) n = F (p + 1) n ⊓ Z := by
      simp only [Z, cycles]
      rw [show p + 1 + (r - 1) = p + r by lia, ← inf_assoc, inf_eq_left.2 hF]
    have h₂ : (Subobject.exists (K.X.d (n - 1) n)).obj
        (cycles K.X F (r - 1) (p - r + 1) (n - 1)) =
          imageSubobject (K.X.d (n - 1) n) ⊓ F p n := by
      rw [cycles, show p - r + 1 + (r - 1) = p by lia, show n - 1 + 1 = n by lia,
        CategoryTheory.Regular.exists_inf_pullback_eq_exists_inf, inf_comm]
      exact boundaries_inf_eq_of_mono_homologyMap K F (fun _ _ ↦ rfl) p (p - r + 1) n (by lia)
    simp only [D, boundaries]
    rw [h₁, h₂, sup_comm]
  have hDZ : D ≤ Z := hD ▸ sup_le hIZ inf_le_right
  have hZ : Z ⊔ F (p + 1) n = kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n :=
    cycles_sup_eq_of_mono_homologyMap K F (fun _ _ ↦ rfl) p (p + r) n (by lia)
  refine ⟨hKZ, ?_, ?_⟩
  · have h : Z ≤ (kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n) ⊓ Z :=
      le_inf (hZ ▸ le_sup_left) le_rfl
    rw [sup_inf_assoc_of_le _ hKZ] at h
    exact h.trans (sup_le_sup_left (le_inf (hD ▸ le_sup_right) inf_le_right) _)
  · rw [inf_eq_left.2 hDZ, hD, inf_comm, sup_inf_assoc_of_le _ (inf_le_left.trans hIK), sup_comm,
      inf_right_comm, inf_comm (F (p + 1) n), inf_eq_left.2 ((inf_le_inf_left _ hF).trans hKZ)]

/-- If, for every `n`, `H^n(F^pK)` is zero for large `p` and `H^n(F^pK) ⟶ H^n(K)` is an
isomorphism for small `p`, then `E_∞^{p,q} ≅ F^pH^n(K) / F^{p+1}H^n(K)` for `n = p + q`. -/
theorem nonempty_pageInfinityIso_inducedFiltrationStep (K : Filtered C)
    (hzero : ∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
      IsZero ((K.filtration.obj (op p)).homology n))
    (hiso : ∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
      IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))
    (p q : ℤ) :
    Nonempty ((spectralSequenceFunctor.obj K).pageInfinity (p, q) ≅
      cokernel (Subobject.ofLE (K.inducedFiltrationStep (p + q) (p + 1))
        (K.inducedFiltrationStep (p + q) p)
        (K.inducedFiltrationStep_antitone (p + q) (by lia)))) := by
  have := hasPageInfinityAt_of_eventually K hzero hiso (p, q)
  obtain ⟨b, hb⟩ := hzero (p + q + 1)
  obtain ⟨a, ha⟩ := hiso (p + q)
  let E := spectralSequenceFunctor.obj K
  obtain ⟨r, hr, hr₁, hrb, hra⟩ : ∃ r, E.rMin (p, q) ≤ r ∧ 1 ≤ r ∧ b ≤ p + r ∧ p - r + 1 ≤ a :=
    ⟨max (E.rMin (p, q)) (max 1 (max (b - p) (p - a + 1))), by lia, by lia, by lia, by lia⟩
  have : E.HasEdgeMonoAtFrom (p, q) r := ⟨(E.rToMin_LE_rMin (p, q)).trans hr⟩
  have : E.HasEdgeEpiAtFrom (p, q) r := ⟨(E.rFromMin_LE_rMin (p, q)).trans hr⟩
  have : Mono (HomologicalComplex.homologyMap (K.filtration.ι.app (op (p + r))) (p + q + 1)) :=
    (hb _ hrb).mono _
  have := ha _ hra
  obtain ⟨h₁, h₂, h₃⟩ := cycles_le_and_kernelSubobject_inf_eq K (p := p) (n := p + q) hr₁
  obtain ⟨e, -⟩ := exists_iso_cokernel_inducedFiltrationStep K (p + q) p inf_le_right inf_le_left
    h₁ h₂ h₃
  exact ⟨E.pageInfinityIso (p, q) r ≪≫ pageIso K r p q (by lia) ≪≫ e⟩

end CochainComplex.Filtered
