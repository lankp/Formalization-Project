/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRatioNoAmple/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.Restriction
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorLargePowersReduction
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Cover
public import SchemeTheory.PropertiesOfSchemes.SectionRingChartBijective.Ratio

/-!
# Functions on a nonvanishing open are ratios of sections, without ampleness

## Main results

* `DCAG.SectionRatioNoAmple.isSectionRatio_of_hasPointwiseNonvanishing`: let `X` be quasi-compact
  and quasi-separated and `L` invertible such that every point lies in the nonvanishing locus of a
  section of a positive power of `L`. Then every function on a nonvanishing open `X_s` is a ratio of
  two sections of a power of `L`, with a denominator that vanishes nowhere on `X_s`.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open DCAG.Ample DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance
open DCAG.GradedSections (powSections)
open DCAG.SectionProduct (globalSection)
open DCAG.SectionExtension (resTop powSec IsSectionRatio exists_tensorPow_ratio)
open DCAG.SectionExtensionNoAmple (HasPointwiseNonvanishing
  exists_common_degree_affine_subcover)

universe u

namespace DCAG.SectionRatioNoAmple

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

/-- Let `a` and `c i` be sections of `L ^⊗ N`, and let `V i` be finitely many affine opens that
cover `X`, have quasi-compact pairwise intersections and lie in the nonvanishing opens of the `c i`.
Then every function `g` on `U = X_a` is a ratio `t / σ` of two sections of a power of `L`, where `σ`
vanishes nowhere on `U`. -/
theorem exists_ratio_of_quasiCompact_cover {N : ℕ} (a : powSections L N)
    {ι : Type u} [Finite ι] (c : ι → powSections L N)
    (U : X.Opens) (hU : nvOpen L a = U)
    (V : ι → X.Opens) (hV : ∀ i, V i ≤ nvOpen L (c i))
    (hcaff : ∀ i, IsAffineOpen (V i))
    (hqc : ∀ i j, IsCompact ((V i ⊓ V j : X.Opens) : Set X))
    (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i) (g : Γ(X, U)) :
    ∃ (p : ℕ) (t σ : Γ(tensorPow L p, ⊤)),
      U ≤ nonvanishingOpen X (tensorPow L p) σ ∧ resTop U t = g • resTop U σ := by
  obtain ⟨m, hm, t, ht⟩ :=
    DCAG.SectionRingChartBijective.exists_ratio_powSec_of_quasiCompact_cover L a c U hU V hV hcaff
      hqc hcover g
  exact ⟨N * m, globalSection X _ t, globalSection X _ (powSec L a m), hU.ge.trans
    (TopologicalSpace.Opens.ext (DCAG.SectionExtension.nvLocus_powSec_of_one_le L a m hm)).ge, ht⟩

end Glue

section Ratio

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

/-- Let `X` be quasi-compact and quasi-separated, and let every point lie in the nonvanishing locus
of a section of a positive power of `L`. Then every function on a nonvanishing open `X_s` is a ratio
of two sections of a power of `L` whose denominator vanishes nowhere on `X_s`. -/
theorem isSectionRatio_of_hasPointwiseNonvanishing [CompactSpace X] [QuasiSeparatedSpace X]
    (hpt : HasPointwiseNonvanishing L) : IsSectionRatio X L := by
  intro n hn s g
  obtain ⟨a₀, ha₀⟩ := exists_powSections_nvLocus_eq L n s
  obtain ⟨N, a, ι, _, c, V, -, -, ha, hVaff, hVle, hcover⟩ :=
    exists_common_degree_affine_subcover L ‹CompactSpace X› hpt hn a₀
  have hqc : ∀ i j, IsCompact ((V i ⊓ V j : X.Opens) : Set X) := fun i j ↦ by
    rw [TopologicalSpace.Opens.coe_inf]
    exact QuasiSeparatedSpace.inter_isCompact (V i : Set X) (V j : Set X)
      (V i).2 (hVaff i).isCompact (V j).2 (hVaff j).isCompact
  obtain ⟨p, t, σ, hle, heq⟩ := exists_ratio_of_quasiCompact_cover L a c
    (DCAG.AmpleTheory.powNonvanishingOpen X L n s)
    (TopologicalSpace.Opens.ext (by
      rw [coe_nvOpen, ha, ha₀, DCAG.AmpleTheory.coe_powNonvanishingOpen]))
    V hVle hVaff hqc hcover g
  exact ⟨p, exists_tensorPow_ratio L t σ g hle heq⟩

end Ratio

end DCAG.SectionRatioNoAmple
