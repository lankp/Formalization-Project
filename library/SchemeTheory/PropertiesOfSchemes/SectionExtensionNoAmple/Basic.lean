/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtensionNoAmple/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Cover

/-!
# Extension of sections over a nonvanishing open without ampleness

Let `X` be a quasi-compact and quasi-separated scheme and `L` an invertible module such that every
point lies in the nonvanishing locus of a section of a positive power of `L`. Let `F` be a
quasi-coherent module and `a` a section of a positive power of `L`. A section `t` of `F` over `X_a`
extends after multiplication by a power of `a`.

## Main results

* `DCAG.SectionExtensionNoAmple.exists_tensorSection_of_quasiCompact_cover`: the extension with
  respect to finitely many affine opens that cover `X`, have quasi-compact intersections and lie in
  nonvanishing opens.
* `DCAG.SectionExtensionNoAmple.exists_tensorSection_of_hasPointwiseNonvanishing`: the extension,
  with `MonoidalCategory.tensorPow`.
* `DCAG.SectionExtensionNoAmple.exists_tensorPow_tensorSection_of_hasPointwiseNonvanishing`: the
  same with `DCAG.Ample.tensorPowModule`.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.Ample DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance
open DCAG.GradedSections (powSections)
open DCAG.SectionProduct (globalSection)
open DCAG.TensorPowerTrivialize (sectionPow powDeg)
open DCAG.SectionExtension (resTop)
open DCAG.SectionTensorFormula (tensorSection map_tensorSection tensorSection_smul_left
  tensorSection_smul_right)

universe u

namespace DCAG.SectionExtensionNoAmple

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
let `t` be a section of `F` over `U = X_a`. Then there are a multiple `p` of `N`, a section `σ` of
`L ^⊗ p` with `X_σ = U` and a global section of `F ⊗ L ^⊗ p` that restricts to `t ⊗ σ` on `U`. -/
theorem exists_tensorSection_of_quasiCompact_cover (F : X.Modules) [F.IsQuasicoherent] {N : ℕ}
    (a : powSections L N) {ι : Type u} [Finite ι] (c : ι → powSections L N)
    (U : X.Opens) (hU : nvOpen L a = U)
    (V : ι → X.Opens) (hV : ∀ i, V i ≤ nvOpen L (c i))
    (hcaff : ∀ i, IsAffineOpen (V i))
    (hqc : ∀ i j, IsCompact ((V i ⊓ V j : X.Opens) : Set X))
    (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i)
    (t : Γ(F, U)) :
    ∃ (p : ℕ) (σ : Γ(MonoidalCategory.tensorPow L p, ⊤))
        (τ : Γ(F ⊗ MonoidalCategory.tensorPow L p, ⊤)), N ∣ p ∧
      U = nonvanishingOpen X (MonoidalCategory.tensorPow L p) σ ∧
        resTop U τ = tensorSection F (MonoidalCategory.tensorPow L p) t (resTop U σ) := by
  obtain ⟨K, τ, hσ, hτ⟩ :=
    DCAG.ModuleSectionExtension.exists_sectionPow_tensorSection_family_of_quasiCompact_cover L F a c
      U hU V hV hcaff hqc hcover fun _ : Unit ↦ t
  exact ⟨powDeg N K, globalSection X _ (sectionPow L a K), τ (),
    DCAG.TensorPowerTrivialize.powDeg_eq N K ▸ Dvd.intro _ rfl, hσ, hτ ()⟩

end Glue

section Extension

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

/-- Let `X` be quasi-compact and quasi-separated, let every point lie in the nonvanishing locus of a
section of a positive power of `L`, and let `t` be a section of `F` over `U = X_a`, where `a` has
degree `n ≥ 1`. Then there are a multiple `p` of `n`, a section `σ` of `L ^⊗ p` with `X_σ = U` and a
global section of `F ⊗ L ^⊗ p` that restricts to `t ⊗ σ` on `U`. -/
theorem exists_tensorSection_of_hasPointwiseNonvanishing [CompactSpace X]
    [QuasiSeparatedSpace X] (hpt : HasPointwiseNonvanishing L) (F : X.Modules)
    [F.IsQuasicoherent] {n : ℕ} (hn : 1 ≤ n) (a : powSections L n) (U : X.Opens)
    (hU : nvOpen L a = U) (t : Γ(F, U)) :
    ∃ (p : ℕ) (σ : Γ(MonoidalCategory.tensorPow L p, ⊤))
        (τ : Γ(F ⊗ MonoidalCategory.tensorPow L p, ⊤)), n ∣ p ∧
      U = nonvanishingOpen X (MonoidalCategory.tensorPow L p) σ ∧
        resTop U τ = tensorSection F (MonoidalCategory.tensorPow L p) t (resTop U σ) := by
  obtain ⟨N, a', ι, hι, c, V, -, hdvd, ha, hVaff, hVle, hcover⟩ :=
    exists_common_degree_affine_subcover L ‹CompactSpace X› hpt hn a
  have : Finite ι := hι
  have hUeq : nvOpen L a' = U :=
    TopologicalSpace.Opens.ext (by rw [coe_nvOpen, ha, ← coe_nvOpen, hU])
  have hqc : ∀ i j, IsCompact ((V i ⊓ V j : X.Opens) : Set X) := by
    intro i j
    have h := QuasiSeparatedSpace.inter_isCompact (α := X) (V i : Set X) (V j : Set X)
      (V i).2 (hVaff i).isCompact (V j).2 (hVaff j).isCompact
    rwa [TopologicalSpace.Opens.coe_inf]
  obtain ⟨p, σ, τ, hNp, hloc, heq⟩ := exists_tensorSection_of_quasiCompact_cover L F a' c U hUeq
    V hVle hVaff hqc hcover t
  exact ⟨p, σ, τ, hdvd.trans hNp, hloc, heq⟩

/-- Let `X` be quasi-compact and quasi-separated, let every point lie in the nonvanishing locus of a
section of a positive power of `L`, and let `t` be a section of `F` over `X_s`, where `s` is a
section of `L ^⊗ n` and `n ≥ 1`. Then there are a multiple `p` of `n`, a section `σ` of `L ^⊗ p`
with `X_σ = X_s` and a global section of `F ⊗ L ^⊗ p` that restricts to `t ⊗ σ` on `X_s`. -/
theorem exists_tensorPow_tensorSection_of_hasPointwiseNonvanishing [CompactSpace X]
    [QuasiSeparatedSpace X] (hpt : HasPointwiseNonvanishing L) (F : X.Modules)
    [F.IsQuasicoherent] {n : ℕ} (hn : 1 ≤ n) (s : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (t : Γ(F, DCAG.AmpleTheory.powNonvanishingOpen X L n s)) :
    ∃ (p : ℕ) (σ : Γ(tensorPowModule X L (p : ℤ), ⊤))
      (τ : Γ(F ⊗ tensorPowModule X L (p : ℤ), ⊤)), n ∣ p ∧
      DCAG.AmpleTheory.powNonvanishingOpen X L n s =
          DCAG.AmpleTheory.powNonvanishingOpen X L p σ ∧
        resTop (DCAG.AmpleTheory.powNonvanishingOpen X L n s) τ =
          tensorSection F (tensorPowModule X L (p : ℤ)) t
            (resTop (DCAG.AmpleTheory.powNonvanishingOpen X L n s) σ) := by
  obtain ⟨a, ha⟩ := exists_powSections_nvLocus_eq L n s
  obtain ⟨p, σ, τ, hdvd, hσ, heq⟩ := exists_tensorSection_of_hasPointwiseNonvanishing L hpt F hn a
    (DCAG.AmpleTheory.powNonvanishingOpen X L n s)
    (TopologicalSpace.Opens.ext (by
      rw [coe_nvOpen, ha, DCAG.AmpleTheory.coe_powNonvanishingOpen])) t
  have hmod : (MonoidalCategory.tensorPow L p : X.Modules) = tensorPowModule X L (p : ℤ) :=
    DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L p
  refine ⟨p, (eqToIso (C := X.Modules) hmod).hom.app ⊤ σ,
    (eqToIso (C := X.Modules) (congrArg (fun P : X.Modules ↦ F ⊗ P) hmod)).hom.app ⊤ τ,
    hdvd, ?_, ?_⟩
  · refine hσ.trans (TopologicalSpace.Opens.ext ?_)
    rw [coe_nonvanishingOpen, DCAG.AmpleTheory.coe_powNonvanishingOpen,
      nonvanishingLocus_congr (eqToIso (C := X.Modules) hmod) σ]
  · rw [DCAG.SectionExtension.resTop_app, heq,
      DCAG.ModuleSectionExtension.tensorSection_eqToHom,
      DCAG.SectionExtension.resTop_app]

end Extension

end DCAG.SectionExtensionNoAmple
