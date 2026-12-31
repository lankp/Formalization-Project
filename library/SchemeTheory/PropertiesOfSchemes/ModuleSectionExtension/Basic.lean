/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleSectionExtension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOfModules.SectionTensorFormula.Scheme
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Annihilator

/-!
# Extension of sections of a quasi-coherent module over a nonvanishing open

Let `L` be an invertible module on a scheme `X`, `F` a quasi-coherent module and `a` a section of a
positive power of `L`. A section `t` of `F` over `X_a` extends after multiplication by a power of
`a`: some global section of `F ⊗ L ^⊗ p` restricts to `t ⊗ σ` on `X_a`, where `σ` is a section of
`L ^⊗ p` with `X_σ = X_a`.

## Main results

* `DCAG.ModuleSectionExtension.exists_sectionPow_tensorSection_family_of_quasiCompact_cover`: the
  extension of a finite family, if finitely many affine nonvanishing opens of sections of the same
  degree cover `X`.
* `DCAG.ModuleSectionExtension.exists_tensorSection_of_isAmple`,
  `DCAG.ModuleSectionExtension.exists_tensorSection_family_of_isAmple`: the extension for `L` ample,
  with `MonoidalCategory.tensorPow`.
* `DCAG.ModuleSectionExtension.exists_tensorPow_tensorSection_of_isAmple`,
  `DCAG.ModuleSectionExtension.exists_tensorPow_tensorSection_family_of_isAmple`: the same with
  `DCAG.Ample.tensorPowModule`.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.Ample DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance
open DCAG.GradedSections (powSections)
open DCAG.SectionProduct (globalSection)
open DCAG.TensorPowerTrivialize (sectionPow powDeg)
open DCAG.SectionExtension (resTop res_resTop resTop_eq_smul_of_le)
open DCAG.SectionTensorFormula (tensorSection map_tensorSection tensorSection_smul_left
  tensorSection_smul_right)

universe u

namespace DCAG.ModuleSectionExtension

section Glue

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- Let `a` and `c i` be sections of `L ^⊗ N`, let `V i` be finitely many affine opens that cover
`X`, have quasi-compact pairwise intersections and lie in the nonvanishing opens of the `c i`, and
let `t l` be finitely many sections of `F` over `U = X_a`. Then for some `K` there are global
sections `τ l` of `F ⊗ L ^⊗ (N (K + 1))` that restrict to `t l ⊗ a ^ (K + 1)` on `U`. -/
theorem exists_sectionPow_tensorSection_family_of_quasiCompact_cover (F : X.Modules)
    [F.IsQuasicoherent] {N : ℕ}
    (a : powSections L N) {ι : Type u} [Finite ι] (c : ι → powSections L N)
    (U : X.Opens) (hU : nvOpen L a = U)
    (V : ι → X.Opens) (hV : ∀ i, V i ≤ nvOpen L (c i)) (hcaff : ∀ i, IsAffineOpen (V i))
    (hqc : ∀ i j, IsCompact ((V i ⊓ V j : X.Opens) : Set X))
    (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i) {κ : Type*} [Finite κ] (t : κ → Γ(F, U)) :
    ∃ (K : ℕ) (τ : κ → Γ(F ⊗ MonoidalCategory.tensorPow L (powDeg N K), ⊤)),
      U = nonvanishingOpen X (MonoidalCategory.tensorPow L (powDeg N K))
          (globalSection X _ (sectionPow L a K)) ∧
        ∀ l, resTop U (τ l) = tensorSection F (MonoidalCategory.tensorPow L (powDeg N K)) (t l)
          (resTop U (globalSection X _ (sectionPow L a K))) := by
  subst hU
  obtain ⟨f, w, hf, hD, hw, hfw⟩ := DCAG.SectionExtensionNoAmple.exists_ratios
    (MonoidalCategory.tensorPow L N) (globalSection X _ a) (fun i ↦ globalSection X _ (c i)) hV
  have hDU (i : ι) : X.basicOpen (f i) ≤ nvOpen L a := (hD i).ge.trans inf_le_left
  obtain ⟨K, γ, hγ, hγt⟩ := DCAG.SectionExtensionNoAmple.exists_compatible_numerators F hcaff hqc
    f hD hDU w hfw t
  have hc (i j : ι) : resTop (V i ⊓ V j) (globalSection X _ (sectionPow L (c j) K)) =
      w i j ^ (K + 1) • resTop (V i ⊓ V j) (globalSection X _ (sectionPow L (c i) K)) :=
    DCAG.TensorPowerTrivialize.resTop_sectionPow L (c i) (c j) (w i j) (hw i j) K
  have ha (i : ι) : resTop (V i) (globalSection X _ (sectionPow L a K)) =
      f i ^ (K + 1) • resTop (V i) (globalSection X _ (sectionPow L (c i) K)) :=
    DCAG.TensorPowerTrivialize.resTop_sectionPow L (c i) a (f i) (hf i) K
  choose τ hτ using fun l ↦ DCAG.SectionExtensionNoAmple.exists_resTop_eq _ hcover
    (fun i ↦ tensorSection F (MonoidalCategory.tensorPow L (powDeg N K)) (γ i l)
      (resTop (V i) (globalSection X _ (sectionPow L (c i) K)))) fun i j ↦ by
      simp only [res] at hγ ⊢
      rw [map_tensorSection, map_tensorSection, res_resTop, res_resTop, hc i j,
        tensorSection_smul_right, ← tensorSection_smul_left, hγ i j l]
  refine ⟨K, τ, (DCAG.TensorPowerTrivialize.nonvanishingOpen_sectionPow L a K).symm, fun l ↦
    DCAG.SectionExtensionNoAmple.eq_of_forall_res_eq (U := nvOpen L a) _ hcover hD hDU fun i ↦ ?_⟩
  simp only [res, resR] at hγt ⊢
  rw [res_resTop, ← res_resTop (τ l) (X.basicOpen_le (f i)), hτ l i, map_tensorSection, res_resTop,
    hγt i l, map_tensorSection, res_resTop, resTop_eq_smul_of_le _ (X.basicOpen_le (f i))
      (f i ^ (K + 1)) (ha i), map_pow, tensorSection_smul_right]
  exact tensorSection_smul_left ..

/-- Let `a` and `c i` be sections of `L ^⊗ N`, where the nonvanishing opens `V i` of the finitely
many `c i` are affine and cover `X`, and let `t l` be finitely many sections of `F` over `U = X_a`.
Then there are a positive multiple `p` of `N`, a section `σ` of `L ^⊗ p` with `X_σ = U`, and global
sections `τ l` of `F ⊗ L ^⊗ p` that restrict to `t l ⊗ σ` on `U`. -/
theorem exists_tensorSection_family_of_affine_cover (F : X.Modules) [F.IsQuasicoherent] {N : ℕ}
    (a : powSections L N) {ι : Type u} [Finite ι] (c : ι → powSections L N)
    (U : X.Opens) (hU : nvOpen L a = U)
    (V : ι → X.Opens) (hV : ∀ i, nvOpen L (c i) = V i)
    (hcaff : ∀ i, IsAffineOpen (V i)) (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i)
    {κ : Type u} [Finite κ] (t : κ → Γ(F, U)) :
    ∃ (p : ℕ) (σ : Γ(MonoidalCategory.tensorPow L p, ⊤))
        (τ : κ → Γ(F ⊗ MonoidalCategory.tensorPow L p, ⊤)),
      (∃ k : ℕ, p = N * (k + 1)) ∧
      U = nonvanishingOpen X (MonoidalCategory.tensorPow L p) σ ∧
        ∀ l, resTop U (τ l) = tensorSection F (MonoidalCategory.tensorPow L p) (t l) (resTop U σ) :=
            by
  have hqc (i j : ι) : IsCompact ((V i ⊓ V j : X.Opens) : Set X) := by
    rw [← hV j]
    exact (DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen
      (MonoidalCategory.tensorPow L N) (globalSection X _ (c j)) (hcaff i)).isCompact
  obtain ⟨K, τ, hσ, hτ⟩ := exists_sectionPow_tensorSection_family_of_quasiCompact_cover L F a c U hU
    V (fun i ↦ (hV i).ge) hcaff hqc hcover t
  exact ⟨powDeg N K, globalSection X _ (sectionPow L a K), τ,
    ⟨K, DCAG.TensorPowerTrivialize.powDeg_eq N K⟩, hσ, hτ⟩

/-- Let `a` and `c i` be sections of `L ^⊗ N`, where the nonvanishing opens `V i` of the finitely
many `c i` are affine and cover `X`, and let `t` be a section of `F` over `U = X_a`. Then there are
a section `σ` of some `L ^⊗ p` with `X_σ = U` and a global section of `F ⊗ L ^⊗ p` that restricts to
`t ⊗ σ` on `U`. -/
theorem exists_tensorSection_of_affine_cover (F : X.Modules) [F.IsQuasicoherent] {N : ℕ}
    (a : powSections L N) {ι : Type u} [Finite ι] (c : ι → powSections L N)
    (U : X.Opens) (hU : nvOpen L a = U)
    (V : ι → X.Opens) (hV : ∀ i, nvOpen L (c i) = V i)
    (hcaff : ∀ i, IsAffineOpen (V i)) (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i)
    (t : Γ(F, U)) :
    ∃ (p : ℕ) (σ : Γ(MonoidalCategory.tensorPow L p, ⊤))
        (τ : Γ(F ⊗ MonoidalCategory.tensorPow L p, ⊤)),
      U = nonvanishingOpen X (MonoidalCategory.tensorPow L p) σ ∧
        resTop U τ = tensorSection F (MonoidalCategory.tensorPow L p) t (resTop U σ) := by
  obtain ⟨p, σ, τ, -, hσ, hτ⟩ := exists_tensorSection_family_of_affine_cover L F a c U hU V hV
    hcaff hcover (κ := PUnit.{u + 1}) (fun _ ↦ t)
  exact ⟨p, σ, τ PUnit.unit, hσ, hτ PUnit.unit⟩

end Glue

section Ample

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- If `L` is ample and `t` is a section of `F` over `U = X_a`, then there are a section `σ` of some
`L ^⊗ p` with `X_σ = U` and a global section of `F ⊗ L ^⊗ p` that restricts to `t ⊗ σ` on `U`. -/
theorem exists_tensorSection_of_isAmple (hL : IsAmple X L) (F : X.Modules) [F.IsQuasicoherent]
    {n : ℕ} (hn : 1 ≤ n) (a : powSections L n) (U : X.Opens) (hU : nvOpen L a = U)
    (t : Γ(F, U)) :
    ∃ (p : ℕ) (σ : Γ(MonoidalCategory.tensorPow L p, ⊤))
        (τ : Γ(F ⊗ MonoidalCategory.tensorPow L p, ⊤)),
      U = nonvanishingOpen X (MonoidalCategory.tensorPow L p) σ ∧
        resTop U τ = tensorSection F (MonoidalCategory.tensorPow L p) t (resTop U σ) := by
  obtain ⟨N, a', F', c, -, -, ha, hcaff, hcover⟩ :=
    DCAG.SectionExtension.exists_common_degree_affine_cover L hL hn a
  have hUeq : nvOpen L a' = U := TopologicalSpace.Opens.ext (by
    rw [coe_nvOpen, ha, ← coe_nvOpen, hU])
  exact exists_tensorSection_of_affine_cover L F a' c U hUeq
    (fun i ↦ nvOpen L (c i)) (fun _ ↦ rfl) hcaff hcover t

/-- The isomorphism `F ⊗ M ≅ F ⊗ M'` given by an equality `M = M'` sends `m ⊗ n` to the product of
`m` and the image of `n`. -/
theorem tensorSection_eqToHom (F : X.Modules) {M M' : X.Modules} (hmod : M = M') (U : X.Opens)
    (m : Γ(F, U)) (n : Γ(M, U)) :
    (eqToIso (C := X.Modules) (congrArg (fun P : X.Modules ↦ F ⊗ P) hmod)).hom.app U
        (tensorSection F M m n)
      = tensorSection F M' m ((eqToIso (C := X.Modules) hmod).hom.app U n) := by
  subst hmod
  simp

/-- Extended sections of `F ⊗ MonoidalCategory.tensorPow L p` give extended sections of
`F ⊗ tensorPowModule X L p`. -/
private theorem exists_tensorPow_of_natTensorPow (F : X.Modules) {κ : Type u} (U : X.Opens)
    (p : ℕ) (σ : Γ(MonoidalCategory.tensorPow L p, ⊤))
        (τ : κ → Γ(F ⊗ MonoidalCategory.tensorPow L p, ⊤))
    (t : κ → Γ(F, U)) (hσ : U = nonvanishingOpen X (MonoidalCategory.tensorPow L p) σ)
    (heq : ∀ l, resTop U (τ l) = tensorSection F (MonoidalCategory.tensorPow L p) (t l)
        (resTop U σ)) :
    ∃ (σ' : Γ(tensorPowModule X L (p : ℤ), ⊤))
      (τ' : κ → Γ(F ⊗ tensorPowModule X L (p : ℤ), ⊤)),
      U = DCAG.AmpleTheory.powNonvanishingOpen X L p σ' ∧
        ∀ l, resTop U (τ' l) = tensorSection F (tensorPowModule X L (p : ℤ)) (t l)
          (resTop U σ') := by
  have hmod : (MonoidalCategory.tensorPow L p : X.Modules) = tensorPowModule X L (p : ℤ) :=
    DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L p
  refine ⟨(eqToIso (C := X.Modules) hmod).hom.app ⊤ σ,
    fun l ↦ (eqToIso (C := X.Modules) (congrArg (fun P : X.Modules ↦ F ⊗ P) hmod)).hom.app ⊤
      (τ l), ?_, fun l ↦ ?_⟩
  · refine hσ.trans (TopologicalSpace.Opens.ext ?_)
    rw [coe_nonvanishingOpen, DCAG.AmpleTheory.coe_powNonvanishingOpen,
      nonvanishingLocus_congr (eqToIso (C := X.Modules) hmod) σ]
  · rw [DCAG.SectionExtension.resTop_app, heq l, tensorSection_eqToHom,
      DCAG.SectionExtension.resTop_app]

/-- If `L` is ample and `t` is a section of `F` over `X_s`, where `s` is a section of a positive
power of `L`, then there are a section `σ` of some `L ^⊗ p` with `X_σ = X_s` and a global section of
`F ⊗ L ^⊗ p` that restricts to `t ⊗ σ` on `X_s`. -/
theorem exists_tensorPow_tensorSection_of_isAmple (hL : IsAmple X L) (F : X.Modules)
    [F.IsQuasicoherent] {n : ℕ} (hn : 1 ≤ n) (s : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (t : Γ(F, DCAG.AmpleTheory.powNonvanishingOpen X L n s)) :
    ∃ (p : ℕ) (σ : Γ(tensorPowModule X L (p : ℤ), ⊤))
      (τ : Γ(F ⊗ tensorPowModule X L (p : ℤ), ⊤)),
      DCAG.AmpleTheory.powNonvanishingOpen X L n s =
          DCAG.AmpleTheory.powNonvanishingOpen X L p σ ∧
        resTop (DCAG.AmpleTheory.powNonvanishingOpen X L n s) τ =
          tensorSection F (tensorPowModule X L (p : ℤ)) t
            (resTop (DCAG.AmpleTheory.powNonvanishingOpen X L n s) σ) := by
  obtain ⟨a, ha⟩ := exists_powSections_nvLocus_eq L n s
  obtain ⟨p, σ, τ, hσ, heq⟩ := exists_tensorSection_of_isAmple L hL F hn a
    (DCAG.AmpleTheory.powNonvanishingOpen X L n s)
    (TopologicalSpace.Opens.ext (by
      rw [coe_nvOpen, ha, DCAG.AmpleTheory.coe_powNonvanishingOpen])) t
  obtain ⟨σ', τ', hσ', heq'⟩ := exists_tensorPow_of_natTensorPow L F _ p σ
    (fun _ : PUnit.{u + 1} ↦ τ) (fun _ ↦ t) hσ fun _ ↦ heq
  exact ⟨p, σ', τ' PUnit.unit, hσ', heq' PUnit.unit⟩

/-- If `L` is ample and `t l` are finitely many sections of `F` over `U = X_a`, where `a` has degree
`n`, then there are a positive multiple `p` of `n`, a section `σ` of `L ^⊗ p` with `X_σ = U`, and
global sections `τ l` of `F ⊗ L ^⊗ p` that restrict to `t l ⊗ σ` on `U`. -/
theorem exists_tensorSection_family_of_isAmple (hL : IsAmple X L) (F : X.Modules)
    [F.IsQuasicoherent] {n : ℕ} (hn : 1 ≤ n) (a : powSections L n) (U : X.Opens)
    (hU : nvOpen L a = U) {κ : Type u} [Finite κ] (t : κ → Γ(F, U)) :
    ∃ (p : ℕ) (σ : Γ(MonoidalCategory.tensorPow L p, ⊤))
        (τ : κ → Γ(F ⊗ MonoidalCategory.tensorPow L p, ⊤)),
      (∃ e : ℕ, 1 ≤ e ∧ p = n * e) ∧
      U = nonvanishingOpen X (MonoidalCategory.tensorPow L p) σ ∧
        ∀ l, resTop U (τ l) = tensorSection F (MonoidalCategory.tensorPow L p) (t l) (resTop U σ) :=
            by
  obtain ⟨N, a', F', c, hN1, hdvd, ha, hcaff, hcover⟩ :=
    DCAG.SectionExtension.exists_common_degree_affine_cover L hL hn a
  obtain ⟨m, rfl⟩ := hdvd
  have hUeq : nvOpen L a' = U := TopologicalSpace.Opens.ext (by
    rw [coe_nvOpen, ha, ← coe_nvOpen, hU])
  obtain ⟨p, σ, τ, ⟨k, hk⟩, hσ, heq⟩ := exists_tensorSection_family_of_affine_cover L F a' c U
    hUeq (fun i ↦ nvOpen L (c i)) (fun _ ↦ rfl) hcaff hcover t
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h ↦ by simp [h] at hN1
  exact ⟨p, σ, τ, ⟨m * (k + 1), Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by lia) (by lia)), by rw [hk]; ring⟩, hσ, heq⟩

/-- If `L` is ample and `t l` are finitely many sections of `F` over `X_s`, where `s` is a section
of `L ^⊗ n` and `n ≥ 1`, then there are a positive multiple `p` of `n`, a section `σ` of `L ^⊗ p`
with `X_σ = X_s`, and global sections `τ l` of `F ⊗ L ^⊗ p` that restrict to `t l ⊗ σ` on `X_s`. -/
theorem exists_tensorPow_tensorSection_family_of_isAmple (hL : IsAmple X L) (F : X.Modules)
    [F.IsQuasicoherent] {n : ℕ} (hn : 1 ≤ n) (s : Γ(tensorPowModule X L (n : ℤ), ⊤))
    {κ : Type u} [Finite κ]
    (t : κ → Γ(F, DCAG.AmpleTheory.powNonvanishingOpen X L n s)) :
    ∃ (p : ℕ) (σ : Γ(tensorPowModule X L (p : ℤ), ⊤))
      (τ : κ → Γ(F ⊗ tensorPowModule X L (p : ℤ), ⊤)), (∃ e : ℕ, 1 ≤ e ∧ p = n * e) ∧
      DCAG.AmpleTheory.powNonvanishingOpen X L n s =
          DCAG.AmpleTheory.powNonvanishingOpen X L p σ ∧
        ∀ l, resTop (DCAG.AmpleTheory.powNonvanishingOpen X L n s) (τ l) =
          tensorSection F (tensorPowModule X L (p : ℤ)) (t l)
            (resTop (DCAG.AmpleTheory.powNonvanishingOpen X L n s) σ) := by
  obtain ⟨a, ha⟩ := exists_powSections_nvLocus_eq L n s
  obtain ⟨p, σ, τ, hdvd, hσ, heq⟩ := exists_tensorSection_family_of_isAmple L hL F hn a
    (DCAG.AmpleTheory.powNonvanishingOpen X L n s)
    (TopologicalSpace.Opens.ext (by
      rw [coe_nvOpen, ha, DCAG.AmpleTheory.coe_powNonvanishingOpen])) t
  obtain ⟨σ', τ', hσ', heq'⟩ := exists_tensorPow_of_natTensorPow L F _ p σ τ t hσ heq
  exact ⟨p, σ', τ', hdvd, hσ', heq'⟩

end Ample

end DCAG.ModuleSectionExtension
