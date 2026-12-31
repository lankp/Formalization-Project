/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePullbackDatum/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorLargePowersReduction
public import SchemeTheory.PropertiesOfSchemes.AmpleQuasiAffinePullback.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.Divisors.NonvanishingLocusRestrict
public import SchemeTheory.MorphismsOfSchemes.PullbackExtension.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionPowerOverOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSectionProduct.Consumer

/-!
# Ample modules on the source of a morphism

Let `f : X ⟶ S` be a morphism, `ℒ` an invertible `𝒪_X`-module that is ample relative to `f`, and `ℳ`
an ample invertible `𝒪_S`-module.

## Main results

* `DCAG.AmplePullbackDatum.exists_threshold_isAmple`: the module `ℒ ⊗ f^* ℳ^a` is ample for all
  large `a`.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory DCAG.ModuleStalk
open DCAG.AmpleEventualGeneration (tensorPowAdd)
open DCAG.AmpleLocallyClosed (pullbackModule)
open DCAG.NonvanishingLocusRestrict (mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection
  nonvanishingLocusOn mem_nonvanishingLocusOn_iff restrictSection_sectionOfRestrictGlobalSection)
open DCAG.SectionPowerOpen (nonvanishingOpenOn)
open DCAG.SectionPowerOverOpen (powSectionOn)
open DCAG.SectionTensorFormula (tensorSection)

universe u

namespace DCAG.AmplePullbackDatum

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso DCAG.SheafInternalHom.isLocalization_sheafify
  DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive
  DCAG.TensorSectionNonvanishing.isInvertibleModule_tensorObj

variable {X S : Scheme.{u}}

/-- The isomorphism `(ℱ ⊗ 𝒩^p) ⊗ 𝒩^q ≅ ℱ ⊗ 𝒩^d` for `p + q = d`. -/
def splitIso (N : X.Modules) [IsInvertibleModule X N] (F : X.Modules) [IsInvertibleModule X F]
    (p q : ℕ) (d : ℤ) (h : (p : ℤ) + (q : ℤ) = d) :
    (((F ⊗ tensorPowModule X N (p : ℤ)) ⊗ tensorPowModule X N (q : ℤ)) : X.Modules) ≅
      DCAG.RelativeVeryAmple.tensorModules X F (tensorPowModule X N d) :=
  α_ F _ _ ≪≫ whiskerLeftIso F (tensorPowAdd h) ≪≫
    DCAG.AmplePullbackPart1.tensorIsoTensorModules X F (tensorPowModule X N d)

/-- Let `ℒ` be ample on an open `W` and `x` a point of `W`. There are `m ≥ 1` and a section of `ℒ^m`
over `W` such that the open where it generates is affine and contains `x`. -/
theorem exists_pos_section_affine_nonvanishingOpenOn
    (L : X.Modules) [IsInvertibleModule X L] (W : X.Opens)
    (hamp : IsAmple W.toScheme (pullbackModule W.ι L)) (x : X) (hx : x ∈ W) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ t : Γ(tensorPowModule X L (m : ℤ), W),
      x ∈ nonvanishingOpenOn (tensorPowModule X L (m : ℤ)) W t ∧
        IsAffineOpen (nonvanishingOpenOn (tensorPowModule X L (m : ℤ)) W t) := by
  obtain ⟨m, hm, σ, hσaff, hxσ⟩ :=
    IsAmple.exists_affine_nonvanishingOpen W.toScheme _ hamp ⟨x, hx⟩
  obtain ⟨σ', hσ'def⟩ :
      ∃ σ' : Γ(pullbackModule W.ι (tensorPowModule X L (m : ℤ)), ⊤),
        σ' = ConcreteCategory.hom (Scheme.Modules.Hom.app
          (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso W.ι L m).symm.hom ⊤) σ :=
    ⟨_, rfl⟩
  have hEq : DCAG.NonvanishingOpen.nonvanishingOpen W.toScheme
      (pullbackModule W.ι (tensorPowModule X L (m : ℤ))) σ' =
      powNonvanishingOpen W.toScheme (pullbackModule W.ι L) m σ := by
    refine Opens.ext ?_
    rw [DCAG.NonvanishingOpen.coe_nonvanishingOpen, coe_powNonvanishingOpen, hσ'def]
    exact nonvanishingLocus_congr
      (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso W.ι L m).symm σ
  refine ⟨m, hm, DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection W
    (tensorPowModule X L (m : ℤ)) σ', ?_, ?_⟩
  · refine (mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection W
      (tensorPowModule X L (m : ℤ)) σ' ⟨x, hx⟩).mp ?_
    rw [← DCAG.NonvanishingOpen.coe_nonvanishingOpen, hEq]
    exact hxσ
  · rw [DCAG.SectionPowerOpen.isAffineOpen_nonvanishingOpenOn_iff,
      restrictSection_sectionOfRestrictGlobalSection, hEq]
    exact hσaff

/-- Let `σ` be a global section of `𝒩^(m'+1)` and `τ` one of `ℒ^(n(m'+1)) ⊗ 𝒩^((m'+1)p')`. If `V` is
the open where both generate, then for every `a > p'` it is the open where some global section of
`ℒ^(n(m'+1)) ⊗ 𝒩^(an(m'+1))` generates. -/
private theorem exists_section_nonvanishingOpen_eq (L N : X.Modules) [IsInvertibleModule X L]
    [IsInvertibleModule X N] {n m' p' a : ℕ} (hn : 1 ≤ n) (ha : p' + 1 ≤ a)
    (σ : Γ(tensorPowModule X N ((m' + 1 : ℕ) : ℤ), ⊤))
    (τ : Γ(((tensorPowModule X L ((n * (m' + 1) : ℕ) : ℤ) ⊗
      tensorPowModule X N (((m' + 1) * p' : ℕ) : ℤ)) : X.Modules), ⊤)) (V : X.Opens)
    (hV : nonvanishingLocus _ τ ∩ nonvanishingLocus _ σ = V) :
    ∃ s : Γ(DCAG.RelativeVeryAmple.tensorModules X (tensorPowModule X L ((n * (m' + 1) : ℕ) : ℤ))
        (tensorPowModule X N ((a : ℤ) * ((n * (m' + 1) : ℕ) : ℤ))), ⊤),
      DCAG.NonvanishingOpen.nonvanishingOpen X _ s = V := by
  have hane : a ≤ a * n := Nat.le_mul_of_pos_right a hn
  obtain ⟨b', hb'⟩ : ∃ b', a * n = p' + (b' + 1) := ⟨a * n - p' - 1, by lia⟩
  have hnat : (m' + 1) * p' + (m' + 1) * (b' + 1) = a * (n * (m' + 1)) := by
    rw [← Nat.mul_add, ← hb']; ring
  have hd : (((m' + 1) * p' : ℕ) : ℤ) + (((m' + 1) * (b' + 1) : ℕ) : ℤ) =
      (a : ℤ) * ((n * (m' + 1) : ℕ) : ℤ) := by exact_mod_cast hnat
  refine ⟨(splitIso N (tensorPowModule X L ((n * (m' + 1) : ℕ) : ℤ)) ((m' + 1) * p')
      ((m' + 1) * (b' + 1)) ((a : ℤ) * ((n * (m' + 1) : ℕ) : ℤ)) hd).hom.app ⊤
      (tensorSection _ (tensorPowModule X N (((m' + 1) * (b' + 1) : ℕ) : ℤ)) τ
        (powSectionOn N (m' + 1) σ b')), Opens.ext ?_⟩
  rw [DCAG.NonvanishingOpen.coe_nonvanishingOpen, nonvanishingLocus_congr,
    DCAG.TensorSectionProduct.nonvanishingLocus_tensorSection,
    DCAG.SectionPowerOverOpen.nonvanishingLocus_powSectionOn_top N (m' + 1) σ b', hV]

/-! ### Ampleness -/

variable (f : X ⟶ S) (L : X.Modules) (M : S.Modules)
  [IsInvertibleModule X L] [IsInvertibleModule S M]

/-- Let `ℒ` be ample relative to `f` and `ℳ` ample. For every point `x` of `X` there are `e` and an
affine open neighbourhood `V` of `x` such that for every `a ≥ e` the open `V` is the locus where a
global section of some positive power of `ℒ ⊗ f^* ℳ^a` generates. -/
theorem eventualAffineDatum (hL : DCAG.RelativeAmple.IsRelativelyAmple f L) (hM : IsAmple S M) :
    DCAG.AmplePullbackPart1.EventualAffineDatum f L M := by
  intro x
  obtain ⟨m, hm, t, -, hfx, hσ, hamp⟩ :=
    DCAG.AmplePullbackPart1.exists_isAmple_preimage_of_isRelativelyAmple f L M hL hM x
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by lia⟩
  have hxW : x ∈ f ⁻¹ᵁ powNonvanishingOpen S M (m' + 1) t := hfx
  rw [← hσ] at hxW hamp
  set N := pullbackModule f M with hNdef
  set σ₀ := DCAG.NonvanishingPullback.pullbackPowSection f M (m' + 1) t with hσ₀def
  set W := powNonvanishingOpen X N (m' + 1) σ₀ with hWdef
  obtain ⟨n, hn, u, hxu, haffu⟩ := exists_pos_section_affine_nonvanishingOpenOn L W hamp x hxW
  have : CompactSpace X := DCAG.AmplePullbackPart1.compactSpace_of_isAmple f L M hL hM
  have : QuasiSeparatedSpace X :=
    DCAG.AmpleQuasiSeparated.quasiSeparatedSpace_of_isRelativelyAmple f L M hL hM
  have : (tensorPowModule X L ((n * (m' + 1) : ℕ) : ℤ)).IsQuasicoherent :=
    DCAG.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule L _
  obtain ⟨p, σ', τ, ⟨p', rfl⟩, hWp, hτ⟩ :=
    DCAG.TensorSectionProduct.exists_tensorPow_tensorSection_nonvanishingLocus N
      (DCAG.SectionExtensionNoAmple.hasPointwiseNonvanishing_pullbackModule_of_isAmple f M hM)
      (tensorPowModule X L ((n * (m' + 1) : ℕ) : ℤ)) hm σ₀ (powSectionOn L n u m')
  refine ⟨p' + 1, nonvanishingOpenOn (tensorPowModule X L (n : ℤ)) W u, hxu, haffu,
    fun a ha ↦ ⟨n * (m' + 1), Nat.mul_pos hn (Nat.succ_pos m'),
      exists_section_nonvanishingOpen_eq L N hn ha σ₀ τ _ ?_⟩⟩
  rw [show nonvanishingLocus _ σ₀ = (W : Set X) from rfl,
    ← DCAG.SectionPowerOverOpen.nonvanishingOpenOn_powSectionOn L n u m',
    DCAG.SectionPowerOpen.coe_nonvanishingOpenOn]
  refine Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · exact (mem_nonvanishingLocusOn_iff _ W hy.2).mpr ((hτ y hy.2).mp hy.1)
  · exact ⟨(hτ y hy.1).mpr ((mem_nonvanishingLocusOn_iff _ W hy.1).mp hy), hy.1⟩

/-- Let `ℒ` be ample relative to `f : X ⟶ S` and `ℳ` an ample invertible `𝒪_S`-module. The module `ℒ
⊗ f^* ℳ^a` is ample for all large `a` ([Stacks, Tag 0892]). -/
@[stacks 0892 "part (1)"]
theorem exists_threshold_isAmple (hL : DCAG.RelativeAmple.IsRelativelyAmple f L)
    (hM : IsAmple S M) :
    ∃ n : ℕ, ∀ a : ℕ, n ≤ a →
      IsAmple X (DCAG.AmplePullbackPart1.tensorPullbackPowModule f L M a) :=
  DCAG.AmplePullbackPart1.exists_threshold_isAmple f L M
    (DCAG.AmplePullbackPart1.compactSpace_of_isAmple f L M hL hM)
    (eventualAffineDatum f L M hL hM)

end DCAG.AmplePullbackDatum
