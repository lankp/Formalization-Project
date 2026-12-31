/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingChartBijective/Ratio.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Annihilator
public import SchemeTheory.PropertiesOfSchemes.SectionRingProjOverlap.Basic

/-!
# Functions on a nonvanishing open are ratios of sections

Let `L` be an invertible module on a scheme `X` and `a` a homogeneous element of the section ring.

## Main results

* `DCAG.SectionRingChartBijective.exists_ratio_powSec_of_quasiCompact_cover`: if finitely many
  affine nonvanishing opens of elements of the same degree as `a` cover `X`, then every function on
  `X_a` is `t / a ^ m` for some `m ≥ 1` and some homogeneous `t`.
* `DCAG.SectionRingChartBijective.exists_ratio_powSec`: the same for `L` ample and `a` of positive
  degree.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.Ample DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance
open DCAG.GradedSections (powSections mul sectionRing)
open DCAG.SectionProduct (globalSection)
open DCAG.ModuleSectionExtension (res resR)
open DCAG.SectionExtension (powSec resTop res_resTop resTop_eq_smul_of_le
  exists_common_degree_affine_cover resTop_globalSection_powSec nvLocus_powSec_of_one_le)

universe u

namespace DCAG.SectionRingChartBijective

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

variable {X : Scheme.{u}} (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]

/-- Let `a` and `c i` be elements of degree `N` of the section ring, and let `V i` be finitely many
affine opens that cover `X`, have quasi-compact pairwise intersections and lie in the nonvanishing
opens of the `c i`. For a function `g` on `U = X_a` there are `m ≥ 1` and an element `t` of degree
`N m` with `t = g • a ^ m` on `U`. -/
theorem exists_ratio_powSec_of_quasiCompact_cover {N : ℕ} (a : powSections L N)
    {ι : Type u} [Finite ι] (c : ι → powSections L N)
    (U : X.Opens) (hU : nvOpen L a = U)
    (V : ι → X.Opens) (hV : ∀ i, V i ≤ nvOpen L (c i)) (hcaff : ∀ i, IsAffineOpen (V i))
    (hqc : ∀ i j, IsCompact ((V i ⊓ V j : X.Opens) : Set X))
    (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i) (g : Γ(X, U)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ t : powSections L (N * m),
      resTop U (globalSection X _ t)
        = g • resTop U (globalSection X _ (powSec L a m)) := by
  subst hU
  obtain ⟨f, w, hf, hD, hw, hfw⟩ := DCAG.SectionExtensionNoAmple.exists_ratios
    (MonoidalCategory.tensorPow L N) (globalSection X _ a) (fun i ↦ globalSection X _ (c i)) hV
  have hDU (i : ι) : X.basicOpen (f i) ≤ nvOpen L a := (hD i).ge.trans inf_le_left
  obtain ⟨K, γ, hγ, hγg⟩ := DCAG.SectionExtensionNoAmple.exists_compatible_ratio_numerators hcaff
    hqc f hD hDU w hfw g
  have hc (i j : ι) := resTop_globalSection_powSec L (c i) (c j) (w i j) (hw i j) (K + 1)
  have ha (i : ι) := resTop_globalSection_powSec L (c i) a (f i) (hf i) (K + 1)
  obtain ⟨t, ht⟩ := DCAG.SectionExtensionNoAmple.exists_resTop_eq _ hcover
    (fun i ↦ γ i • resTop (V i) (globalSection X _ (powSec L (c i) (K + 1)))) fun i j ↦ by
      simp only [res, resR] at hγ ⊢
      rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, res_resTop, res_resTop, hc i j,
        smul_smul, hγ i j]
      exact congrArg (· • _) (mul_comm _ _)
  let e := DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
    (MonoidalCategory.tensorPow L (N * (K + 1)))
  have he : globalSection X _ (e.symm t) = t := e.apply_symm_apply t
  refine ⟨K + 1, Nat.le_add_left 1 K, e.symm t,
    DCAG.SectionExtensionNoAmple.eq_of_forall_res_eq (U := nvOpen L a) _ hcover hD hDU fun i ↦ ?_⟩
  simp only [res, resR] at hγg ⊢
  rw [he, res_resTop, ← res_resTop t (X.basicOpen_le (f i)), ht i, Scheme.Modules.map_smul,
    res_resTop, hγg i, Scheme.Modules.map_smul, res_resTop, resTop_eq_smul_of_le _
      (X.basicOpen_le (f i)) (f i ^ (K + 1)) (ha i), map_pow, smul_smul]
  exact congrArg (· • _) (mul_comm _ _)

/-- Let `L` be ample, `a` an element of degree `d ≥ 1` of the section ring and `g` a function on
`X_a`. Then there are `N₀, m ≥ 1` and an element `t` of degree `d N₀ m` with `t = g • (a ^ N₀) ^ m`
on `X_a`. -/
theorem exists_ratio_powSec (hL : IsAmple X L) {d : ℕ} (hd : 1 ≤ d) (a : powSections L d)
    (g : Γ(X, nvOpen L a)) :
    ∃ N₀ m : ℕ, 1 ≤ N₀ ∧ 1 ≤ m ∧ ∃ t : powSections L (d * N₀ * m),
      resTop (nvOpen L a) (globalSection X _ t)
        = g • resTop (nvOpen L a)
            (globalSection X _ (powSec L (powSec L a N₀) m)) := by
  obtain ⟨N, -, F, c, hN1, hdvd, -, hcaff, hcover⟩ :=
    exists_common_degree_affine_cover L hL hd a
  obtain ⟨N₀, rfl⟩ := hdvd
  have hN₀ : 1 ≤ N₀ := Nat.pos_of_ne_zero (by rintro rfl; simp at hN1)
  have hnv : nvOpen L (powSec L a N₀) = nvOpen L a :=
    TopologicalSpace.Opens.ext (by
      rw [coe_nvOpen, coe_nvOpen, nvLocus_powSec_of_one_le L a N₀ hN₀])
  have hqc (i j) : IsCompact ((nvOpen L (c i) ⊓ nvOpen L (c j) : X.Opens) : Set X) :=
    (DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen
      (MonoidalCategory.tensorPow L (d * N₀)) (globalSection X _ (c j)) (hcaff i)).isCompact
  obtain ⟨m, hm, t, ht⟩ := exists_ratio_powSec_of_quasiCompact_cover L (powSec L a N₀) c
    (nvOpen L a) hnv (fun i ↦ nvOpen L (c i)) (fun _ ↦ le_rfl) hcaff hqc hcover g
  exact ⟨N₀, m, hN₀, hm, t, ht⟩

end Monoidal

end DCAG.SectionRingChartBijective
