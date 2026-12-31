/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtensionNoAmple/Cover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Powers
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample

/-!
# Covers by affine opens in nonvanishing loci

Let `L` be an invertible module on a quasi-compact scheme such that every point lies in the
nonvanishing locus of a section of a positive power of `L`. This is weaker than ampleness, since the
loci need not be affine; the pullback of an ample module along any morphism has the property.

## Main definitions

* `DCAG.SectionExtensionNoAmple.HasPointwiseNonvanishing`

## Main results

* `DCAG.SectionExtensionNoAmple.exists_common_degree_affine_subcover`: finitely many sections of one
  power of `L` and affine opens in their nonvanishing loci that cover `X`

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Ample DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance
open DCAG.GradedSections (powSections)

universe u

namespace DCAG.SectionExtensionNoAmple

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

/-- Every point lies in the nonvanishing locus of a section of a positive tensor power of `L`. -/
def HasPointwiseNonvanishing : Prop :=
  ∀ x : X, ∃ (d : ℕ) (b : powSections L d), 1 ≤ d ∧ x ∈ nvOpen L b

/-- Let `X` be quasi-compact, `L` with `HasPointwiseNonvanishing`, and `a` a section of `L^⊗ n` with
`n ≥ 1`. There are a positive multiple `N` of `n`, a section `a'` of `L^⊗ N` with the nonvanishing
locus of `a`, and finitely many sections `c i` of `L^⊗ N` with affine opens `V i` in their
nonvanishing loci that cover `X`. -/
theorem exists_common_degree_affine_subcover (hX : CompactSpace X)
    (hpt : HasPointwiseNonvanishing L) {n : ℕ} (hn : 1 ≤ n) (a : powSections L n) :
    ∃ (N : ℕ) (a' : powSections L N) (ι : Type u) (_ : Finite ι)
      (c : ι → powSections L N) (V : ι → X.Opens),
      1 ≤ N ∧ n ∣ N ∧ nvLocus L a' = nvLocus L a ∧ (∀ i, IsAffineOpen (V i)) ∧
        (∀ i, V i ≤ nvOpen L (c i)) ∧ (⊤ : X.Opens) ≤ ⨆ i, V i := by
  classical
  choose d b hd hmem using hpt
  have hrefine : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧ V ≤ nvOpen L (b x) := by
    intro x
    obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (hmem x) (nvOpen L (b x)).2
    exact ⟨V, hxV, hV, hVle⟩
  choose V hxV hVaff hVle using hrefine
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun y : X ↦ ((V y : X.Opens) : Set X))
    (fun y ↦ (V y).2) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩
  obtain ⟨N₀, b', hN₀, hb'⟩ :=
    DCAG.FinGenFromCover.exists_common_degree_family L (ι := {y : X // y ∈ T})
      (fun i ↦ d i.1) (fun i ↦ hd i.1) fun i ↦ b i.1
  have hN : 1 ≤ n * N₀ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by lia) (by lia))
  obtain ⟨a', ha'⟩ := DCAG.AmpleAffineAvoidance.exists_pow_of_dvd L a (dvd_mul_right n N₀) hN
  choose c hc using fun i ↦
    DCAG.AmpleAffineAvoidance.exists_pow_of_dvd L (b' i) (dvd_mul_left N₀ n) hN
  have hcoe : ∀ i, nvOpen L (c i) = nvOpen L (b i.1) := fun i ↦
    TopologicalSpace.Opens.ext (by rw [coe_nvOpen, coe_nvOpen, hc i, hb' i])
  refine ⟨n * N₀, a', {y : X // y ∈ T}, inferInstance, c, fun i ↦ V i.1, hN,
    dvd_mul_right n N₀, ha', fun i ↦ hVaff i.1, fun i ↦ ?_, fun x _ ↦ ?_⟩
  · rw [hcoe i]; exact hVle i.1
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩

end DCAG.SectionExtensionNoAmple
