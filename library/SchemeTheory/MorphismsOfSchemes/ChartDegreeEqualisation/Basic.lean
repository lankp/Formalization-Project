/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartDegreeEqualisation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.ConstructionsOfSchemes.AmpleImmersionReduction.Generation
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionRingChartBijective.Ratio
public import SchemeTheory.PropertiesOfSchemes.SectionRingProjOverlap.Basic

/-!
# A common denominator for functions on the charts of an ample module

Let `ℒ` be an ample invertible module on `X` and `aᵢ` finitely many sections of one positive power
of `ℒ`. Finitely many functions on each `X_{aᵢ}` are ratios `tᵢⱼ / aᵢ^e` with one exponent `e` for
all of them. So the denominators and numerators are sections of one power of `ℒ`.

## Main results

* `DCAG.ChartDegreeEqualisation.exists_ratio_powSec'`: a function on `X_a` is a ratio with
  denominator a power of `a`.
* `DCAG.ChartDegreeEqualisation.exists_common_exponent_ratio`: the common exponent.
* `DCAG.ChartDegreeEqualisation.exists_family_ratio_eq`: the denominators and numerators as one
  family of generating sections.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.Ample DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance
open DCAG.GradedSections (powSections mul powCongr powCongr_rfl)
open DCAG.SectionProduct (globalSection globalSection_mul globalSection_comp)
open DCAG.SectionRingProjOverlap (of_pow_eq_of_powSec)
open DCAG.SectionExtension (powSec resTop resTop_app_of_res_eq nvLocus_powSec_of_one_le)

universe u

namespace DCAG.ChartDegreeEqualisation

section Monoidal

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules)

/-! ### Powers in the section ring -/

/-- Two homogeneous elements of one degree are equal if they are equal in the section ring. -/
theorem eq_of_of_eq {m : ℕ} {s t : powSections L m}
    (h : DirectSum.of (powSections L) m s = DirectSum.of (powSections L) m t) : s = t := by
  simpa using congrArg (fun z : DirectSum ℕ (powSections L) ↦ z m) h

/-- The identification of the powers of `ℒ` for equal exponents does not change an element of the
section ring. -/
theorem of_comp_powCongr {n m : ℕ} (h : n = m) (s : powSections L n) :
    DirectSum.of (powSections L) m (s ≫ powCongr L h) = DirectSum.of (powSections L) n s := by
  subst h
  rw [powCongr_rfl, Category.comp_id]

/-- The powers of a section satisfy `(a^N)^m = a^(N m)`, up to the identification of the powers of
`ℒ`. -/
theorem powSec_powSec {d : ℕ} (a : powSections L d) (N m : ℕ) (h : d * N * m = d * (N * m)) :
    powSec L (powSec L a N) m ≫ powCongr L h = powSec L a (N * m) := by
  refine eq_of_of_eq L ?_
  rw [of_comp_powCongr, ← of_pow_eq_of_powSec, ← of_pow_eq_of_powSec, ← pow_mul,
    of_pow_eq_of_powSec]

/-- The powers of a section satisfy `a^r a^k = a^(r + k)`, up to the identification of the powers of
`ℒ`. -/
theorem mul_powSec_powSec {d : ℕ} (a : powSections L d) (r k : ℕ)
    (h : d * r + d * k = d * (r + k)) :
    mul (powSec L a r) (powSec L a k) ≫ powCongr L h = powSec L a (r + k) := by
  refine eq_of_of_eq L ?_
  rw [of_comp_powCongr, ← DCAG.SectionProduct.of_mul_of, ← of_pow_eq_of_powSec,
    ← of_pow_eq_of_powSec, ← pow_add, of_pow_eq_of_powSec]

/-! ### Ratios of sections -/

/-- If `t = g σ` on `U`, then `u t = g (u σ)` on `U` for every homogeneous element `u`. -/
theorem resTop_ratio_mul {p q : ℕ} (u : powSections L p) {t σ : powSections L q} {U : X.Opens}
    (g : Γ(X, U))
    (hts : resTop U (globalSection X _ t) = g • resTop U (globalSection X _ σ)) :
    resTop U (globalSection X _ (mul u t)) = g • resTop U (globalSection X _ (mul u σ)) := by
  rw [globalSection_mul, globalSection_mul]
  exact resTop_app_of_res_eq _ g _ _ hts

/-- A relation `t = g σ` on `U` is preserved by the identification of the powers of `ℒ` for equal
exponents. -/
theorem resTop_ratio_powCongr {n m : ℕ} (h : n = m) {t σ : powSections L n} {U : X.Opens}
    (g : Γ(X, U))
    (hts : resTop U (globalSection X _ t) = g • resTop U (globalSection X _ σ)) :
    resTop U (globalSection X _ (t ≫ powCongr L h))
      = g • resTop U (globalSection X _ (σ ≫ powCongr L h)) := by
  subst h
  simpa using hts

/-- The same, with a name for the image of the denominator. -/
private theorem resTop_ratio_powCongr_of_eq {n m : ℕ} (h : n = m) {t σ : powSections L n}
    {σ' : powSections L m} {U : X.Opens} (g : Γ(X, U)) (hσ : σ ≫ powCongr L h = σ')
    (hts : resTop U (globalSection X _ t) = g • resTop U (globalSection X _ σ)) :
    resTop U (globalSection X _ (t ≫ powCongr L h)) = g • resTop U (globalSection X _ σ') :=
  hσ ▸ resTop_ratio_powCongr L h g hts

/-- If a function on `U` is a ratio with denominator `a^k`, it is one with denominator `a^e` for
every `e ≥ k`. -/
theorem exists_ratio_powSec_of_le {d : ℕ} (a : powSections L d) {U : X.Opens} (g : Γ(X, U))
    {k e : ℕ} (hke : k ≤ e) (t : powSections L (d * k))
    (ht : resTop U (globalSection X _ t) = g • resTop U (globalSection X _ (powSec L a k))) :
    ∃ t' : powSections L (d * e),
      resTop U (globalSection X _ t')
        = g • resTop U (globalSection X _ (powSec L a e)) := by
  obtain ⟨r, rfl⟩ : ∃ r, e = r + k := ⟨e - k, by lia⟩
  have hdeg : d * r + d * k = d * (r + k) := by ring
  refine ⟨mul (powSec L a r) t ≫ powCongr L hdeg, ?_⟩
  exact resTop_ratio_powCongr_of_eq L hdeg g (mul_powSec_powSec L a r k hdeg)
    (resTop_ratio_mul L (powSec L a r) g ht)

variable [DCAG.Ample.IsInvertibleModule X L]

/-- For an ample `ℒ` and a section `a` of a positive power, a function on `X_a` is a ratio with
denominator a positive power of `a`. -/
theorem exists_ratio_powSec' (hL : IsAmple X L) {d : ℕ} (hd : 1 ≤ d) (a : powSections L d)
    (g : Γ(X, nvOpen L a)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ t : powSections L (d * k),
      resTop (nvOpen L a) (globalSection X _ t)
        = g • resTop (nvOpen L a) (globalSection X _ (powSec L a k)) := by
  obtain ⟨N₀, m, hN₀, hm, t, ht⟩ :=
    DCAG.SectionRingChartBijective.exists_ratio_powSec L hL hd a g
  have hdeg : d * N₀ * m = d * (N₀ * m) := by ring
  refine ⟨N₀ * m, Nat.mul_pos (by lia) (by lia),
    t ≫ powCongr L hdeg, ?_⟩
  exact resTop_ratio_powCongr_of_eq L hdeg g (powSec_powSec L a N₀ m hdeg) ht

/-- Let `ℒ` be ample and `aᵢ` finitely many sections of one positive power. Finitely many functions
`gᵢⱼ` on each `X_{aᵢ}` are ratios `tᵢⱼ / aᵢ^e` with one exponent `e`. -/
theorem exists_common_exponent_ratio (hL : IsAmple X L) {d : ℕ} (hd : 1 ≤ d)
    {ι : Type*} [Finite ι] (a : ι → powSections L d)
    {κ : ι → Type*} [∀ i, Finite (κ i)] (g : ∀ i, κ i → Γ(X, nvOpen L (a i))) :
    ∃ e : ℕ, 1 ≤ e ∧ ∃ t : ∀ i, κ i → powSections L (d * e),
      ∀ (i : ι) (j : κ i),
        resTop (nvOpen L (a i)) (globalSection X _ (t i j))
          = g i j • resTop (nvOpen L (a i)) (globalSection X _ (powSec L (a i) e)) := by
  classical
  choose k hk t ht using fun (i : ι) (j : κ i) ↦ exists_ratio_powSec' L hL hd (a i) (g i j)
  obtain ⟨K, hK⟩ := Finite.exists_le fun q : Sigma κ ↦ k q.1 q.2
  refine ⟨K + 1, by lia, ?_⟩
  choose t' ht' using fun (i : ι) (j : κ i) ↦
    exists_ratio_powSec_of_le L (a i) (g i j)
      (le_trans (hK ⟨i, j⟩) (Nat.le_succ K)) (t i j) (ht i j)
  exact ⟨t', ht'⟩

/-- Let `ℒ` be ample and `aᵢ` finitely many sections of one positive power. There are sections `σᵢ`
and `bᵢⱼ` of one positive power of `ℒ` such that `X_{σᵢ} = X_{aᵢ}` and `gᵢⱼ = bᵢⱼ / σᵢ`. -/
theorem exists_common_exponent_ratio_tensorPow (hL : IsAmple X L) {d : ℕ} (hd : 1 ≤ d)
    {ι : Type*} [Finite ι] (a : ι → powSections L d)
    {κ : ι → Type*} [∀ i, Finite (κ i)] (g : ∀ i, κ i → Γ(X, nvOpen L (a i))) :
    ∃ (N : ℕ) (σ : ι → Γ(tensorPowModule X L (N : ℤ), ⊤))
      (b : ∀ i, κ i → Γ(tensorPowModule X L (N : ℤ), ⊤)), 1 ≤ N ∧
      (∀ i, nonvanishingOpen X (tensorPowModule X L (N : ℤ)) (σ i) = nvOpen L (a i)) ∧
        ∀ (i : ι) (j : κ i),
          resTop (nvOpen L (a i)) (b i j) = g i j • resTop (nvOpen L (a i)) (σ i) := by
  obtain ⟨e, he, t, ht⟩ := exists_common_exponent_ratio L hL hd a g
  have hmod : (MonoidalCategory.tensorPow L (d * e) : X.Modules) = tensorPowModule X L
      ((d * e : ℕ) : ℤ) :=
    DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L (d * e)
  refine ⟨d * e, fun i ↦ (eqToIso (C := X.Modules) hmod).hom.app ⊤
      (globalSection X _ (powSec L (a i) e)),
    fun i j ↦ (eqToIso (C := X.Modules) hmod).hom.app ⊤ (globalSection X _ (t i j)),
    Nat.mul_pos (by lia) (by lia), fun i ↦ ?_,
    fun i j ↦ ?_⟩
  · refine TopologicalSpace.Opens.ext ?_
    rw [coe_nonvanishingOpen,
      nonvanishingLocus_congr (eqToIso (C := X.Modules) hmod)
        (globalSection X _ (powSec L (a i) e)), coe_nvOpen]
    exact nvLocus_powSec_of_one_le L (a i) e he
  · rw [DCAG.SectionExtension.resTop_app, DCAG.SectionExtension.resTop_app, ht i j,
      Scheme.Modules.Hom.app_smul]

end Monoidal

/-! ### One family of sections -/

section Ratios

variable {X : Scheme.{u}} {M : X.Modules} [DCAG.Ample.IsInvertibleModule X M]

/-- If `sₖ = g sᵢ` on `X_{sᵢ}`, then `g` is the ratio `sₖ / sᵢ`. -/
theorem ratio_eq_of_resTop_eq {ι : Type*} (s : ι → Γ(M, ⊤)) (i k : ι) {U : X.Opens}
    (hU : DCAG.ProjectiveFromSections.nvCover s i = U) (g : Γ(X, U))
    (h : resTop U (s k) = g • resTop U (s i)) :
    DCAG.ProjectiveFromSections.ratio s i k
      = DCAG.ProjectiveFromSections.resO (le_of_eq hU) g := by
  subst hU
  have hid : DCAG.ProjectiveFromSections.resO
      (le_of_eq (rfl : DCAG.ProjectiveFromSections.nvCover s i
        = DCAG.ProjectiveFromSections.nvCover s i)) g = g := by
    simp [DCAG.ProjectiveFromSections.resO]
  rw [hid]
  exact (DCAG.ProjectiveFromSections.eq_div (s i) le_rfl h.symm).symm

end Ratios

section Assembly

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]

/-- Let `ℒ` be ample and `aᵢ` finitely many sections of one positive power whose nonvanishing opens
cover `X`. Given finitely many functions `gᵢⱼ` on each `X_{aᵢ}`, some positive power of `ℒ` has
generating sections, indexed by the `i` and the pairs `(i, j)`, such that the open of `i` is
`X_{aᵢ}` and the ratio of `(i, j)` and `i` is `gᵢⱼ`. -/
theorem exists_family_ratio_eq (hL : IsAmple X L) {d : ℕ} (hd : 1 ≤ d)
    {ι : Type*} [Finite ι] (a : ι → powSections L d)
    (hcov : ∀ x : X, ∃ i, x ∈ nvOpen L (a i))
    {κ : ι → Type*} [∀ i, Finite (κ i)] (g : ∀ i, κ i → Γ(X, nvOpen L (a i))) :
    ∃ (N : ℕ) (s : ι ⊕ (Σ i, κ i) → Γ(tensorPowModule X L (N : ℤ), ⊤))
      (hnv : ∀ i, DCAG.ProjectiveFromSections.nvCover s (Sum.inl i) = nvOpen L (a i)),
      1 ≤ N ∧ DCAG.ProjectiveFromSections.GeneratesStalks s ∧
        ∀ (i : ι) (j : κ i),
          DCAG.ProjectiveFromSections.ratio s (Sum.inl i) (Sum.inr (Sigma.mk i j))
            = DCAG.ProjectiveFromSections.resO (le_of_eq (hnv i)) (g i j) := by
  obtain ⟨N, σ, b, hN, hnvσ, hratio⟩ := exists_common_exponent_ratio_tensorPow L hL hd a g
  refine ⟨N, Sum.elim σ fun q ↦ b q.1 q.2, hnvσ, hN, ?_, fun i j ↦ ?_⟩
  · refine DCAG.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x ↦ ?_
    obtain ⟨i, hi⟩ := hcov x
    refine ⟨Sum.inl i, ?_⟩
    exact (hnvσ i).ge hi
  · exact ratio_eq_of_resTop_eq _ (Sum.inl i) (Sum.inr (Sigma.mk i j)) (hnvσ i) (g i j)
      (hratio i j)

end Assembly

end DCAG.ChartDegreeEqualisation
