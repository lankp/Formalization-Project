/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/Ample.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Powers
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Numerators
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Powers
public import SchemeTheory.PropertiesOfSchemes.TensorPowerTrivialize.Power
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Extension of functions from a nonvanishing locus

Let `L` be an ample invertible module on a scheme `X` and `s` a global section of a positive power
of `L`. Every function on the nonvanishing locus `X_s` is a ratio of global sections of a power of
`L` ([Stacks, Tag 01PW]).

## Main results

* `DCAG.SectionExtension.isSectionRatio_of_isAmple`: the statement above.
* `DCAG.SectionExtension.exists_common_degree_affine_cover`: `X` is covered by finitely many affine
  nonvanishing loci of sections of one degree, in which a power of `s` lives.
* `DCAG.SectionExtension.exists_ratio_of_affine_cover`: functions are ratios, given such a cover.
* `DCAG.SectionExtension.nvLocus_powSec_of_one_le`: a positive power of a homogeneous section has
  the nonvanishing locus of the section.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open DCAG.Ample DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance
open DCAG.GradedSections (powSections)
open DCAG.SectionProduct (globalSection)
open DCAG.TensorPowerTrivialize (sectionPow powDeg)

universe u

namespace DCAG.SectionExtension

/-! ### Ratios of global sections of an invertible module -/

section Ratio

variable {X : Scheme.{u}} (M : X.Modules)

/-- A relation `t = f • u` over an open `V` restricts to every smaller open. -/
theorem resTop_eq_smul_of_le {u t : Γ(M, ⊤)} {V W : X.Opens} (hWV : W ≤ V) (f : Γ(X, V))
    (h : resTop V t = f • resTop V u) :
    resTop W t = X.presheaf.map (homOfLE hWV).op f • resTop W u := by
  have := congrArg (M.presheaf.map (homOfLE hWV).op) h
  rwa [DCAG.TensorPowerTrivialize.res_resTop, DCAG.TensorPowerTrivialize.map_smul_resTop]
    at this

variable [IsInvertibleModule X M]

/-- Over an open in the nonvanishing locus of `u`, a function `a` is determined by `a • u`. -/
theorem smul_resTop_injective (u : Γ(M, ⊤)) {W : X.Opens} (hW : W ≤ nonvanishingOpen X M u)
    {a b : Γ(X, W)} (h : a • resTop W u = b • resTop W u) : a = b :=
  (DCAG.NonvanishingSpelling.bijective_smul X M u hW).1 h

/-- Over an open in the nonvanishing locus of `u`, every global section `t` is `f • u` for a
function `f`. -/
theorem exists_resTop_eq_smul (u t : Γ(M, ⊤)) {W : X.Opens} (hW : W ≤ nonvanishingOpen X M u) :
    ∃ f : Γ(X, W), resTop W t = f • resTop W u :=
  let ⟨f, hf⟩ := (DCAG.NonvanishingSpelling.bijective_smul X M u hW).2 (resTop W t)
  ⟨f, hf.symm⟩

end Ratio

/-! ### The affine cover -/

section Cover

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

/-- Let `L` be ample. Every point lies in the nonvanishing locus, affine, of a homogeneous section
of positive degree. -/
theorem exists_pos_affine_nvOpen (hL : IsAmple X L) (x : X) :
    ∃ (d : ℕ) (b : powSections L d), 1 ≤ d ∧ x ∈ nvOpen L b ∧ IsAffineOpen (nvOpen L b) := by
  obtain ⟨d, hd, s, W, hW, hxW, hWaff⟩ :=
    IsAmpleForPowers.exists_affine_nonvanishingLocus (pow := tensorPowModule X L) hL x
  obtain ⟨b, hb⟩ := exists_powSections_nvLocus_eq L d s
  have hWeq : nvOpen L b = W := TopologicalSpace.Opens.ext (by rw [coe_nvOpen, hb, hW])
  exact ⟨d, b, hd, hWeq ▸ hxW, hWeq ▸ hWaff⟩

/-- Let `L` be ample and `a` a homogeneous section of positive degree `n`. There are a multiple `N ≥
1` of `n`, a section of degree `N` with the nonvanishing locus of `a`, and finitely many sections of
degree `N` whose nonvanishing loci are affine and cover `X`. -/
theorem exists_common_degree_affine_cover (hL : IsAmple X L) {n : ℕ} (hn : 1 ≤ n)
    (a : powSections L n) :
    ∃ (N : ℕ) (a' : powSections L N) (F : Finset X)
      (c : {y : X // y ∈ F} → powSections L N),
      1 ≤ N ∧ n ∣ N ∧ nvLocus L a' = nvLocus L a ∧ (∀ i, IsAffineOpen (nvOpen L (c i))) ∧
        (⊤ : X.Opens) ≤ ⨆ i, nvOpen L (c i) := by
  have := hL.compactSpace
  choose d b hd hmem haff using exists_pos_affine_nvOpen L hL
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun y : X ↦ nvLocus L (b y))
    (fun y ↦ DCAG.FinGenFromCover.isOpen_nvLocus L (b y))
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, by simpa [← coe_nvOpen] using hmem x⟩
  obtain ⟨N₀, b', hN₀, hb'⟩ :=
    DCAG.FinGenFromCover.exists_common_degree_family L (ι := {y : X // y ∈ F})
      (fun i ↦ d i.1) (fun i ↦ hd i.1) fun i ↦ b i.1
  have hN : 1 ≤ n * N₀ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by lia) (by lia))
  obtain ⟨a', ha'⟩ := DCAG.AmpleAffineAvoidance.exists_pow_of_dvd L a (dvd_mul_right n N₀) hN
  choose c hc using fun i ↦
    DCAG.AmpleAffineAvoidance.exists_pow_of_dvd L (b' i) (dvd_mul_left N₀ n) hN
  have hcoe : ∀ i, nvOpen L (c i) = nvOpen L (b i.1) := fun i ↦
    TopologicalSpace.Opens.ext (by rw [coe_nvOpen, coe_nvOpen, hc i, hb' i])
  refine ⟨n * N₀, a', F, c, hN, dvd_mul_right n N₀, ha', fun i ↦ (hcoe i) ▸ haff i.1, ?_⟩
  intro x _
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, ?_⟩
  rw [hcoe ⟨y, hy⟩]
  simpa [← coe_nvOpen] using hxy

end Cover

/-! ### Repeated restriction -/

section Plumbing

variable {X : Scheme.{u}}

/-- Restricting a function twice is restricting it once. -/
theorem map_res_res {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Γ(X, U)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op x)
      = X.presheaf.map (homOfLE (h₁.trans h₂)).op x := by
  exact (X.presheaf.map_comp_apply _ _ x).symm

/-- Restricting a section of a module twice is restricting it once. -/
theorem map_res_res_module {M : X.Modules} {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U)
    (x : Γ(M, U)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op x)
      = M.presheaf.map (homOfLE (h₁.trans h₂)).op x := by
  exact (M.presheaf.map_comp_apply _ _ x).symm

/-- Restricting the restriction of a global section is restricting the section. -/
theorem res_resTop {M : X.Modules} (u : Γ(M, ⊤)) {W W' : X.Opens} (h : W' ≤ W) :
    M.presheaf.map (homOfLE h).op (resTop W u) = resTop W' u :=
  DCAG.TensorPowerTrivialize.res_resTop M u (homOfLE h)

end Plumbing

/-! ### The gluing argument -/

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

/-- The nonvanishing open of a homogeneous section is that of its global section. -/
theorem nvOpen_eq {k : ℕ} (s : powSections L k) :
    nvOpen L s = nonvanishingOpen X (tensorPow L k) (globalSection X _ s) := rfl

/-- Let `s i` and `σ` be global sections of a module `M` and `y i` functions on the members `V i` of
an open cover such that the sections `y i • s i` agree on intersections and are `g • σ` on
`U ⊓ V i`. Then `g • σ` is the restriction of a global section to `U`. -/
theorem exists_resTop_eq_smul_of_cover {M : X.Modules} {ι : Type u} {V : ι → X.Opens}
    (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i) {U : X.Opens} (y : ∀ i, Γ(X, V i)) (s : ι → Γ(M, ⊤))
    (σ : Γ(M, ⊤)) (g : Γ(X, U))
    (hy : ∀ i j, X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (y i) •
        resTop (V i ⊓ V j) (s i) =
      X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (y j) •
        resTop (V i ⊓ V j) (s j))
    (hU : ∀ i, X.presheaf.map (homOfLE (inf_le_right : U ⊓ V i ≤ V i)).op (y i) •
        resTop (U ⊓ V i) (s i) =
      X.presheaf.map (homOfLE (inf_le_left : U ⊓ V i ≤ U)).op g • resTop (U ⊓ V i) σ) :
    ∃ t : Γ(M, ⊤), resTop U t = g • resTop U σ := by
  have hcompat : TopCat.Presheaf.IsCompatible M.presheaf V (fun i ↦ y i • resTop (V i) (s i)) := by
    intro i j
    exact (Scheme.Modules.map_smul ..).trans
      ((congrArg _ (res_resTop _ _)).trans ((hy i j).trans
        ((congrArg _ (res_resTop _ _)).symm.trans (Scheme.Modules.map_smul ..).symm)))
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨M.presheaf, M.isSheaf⟩ :
    TopCat.Sheaf Ab X) V ⊤ (fun _ ↦ homOfLE le_top) hcover _ hcompat
  refine ⟨t, TopCat.Presheaf.IsSheaf.section_ext M.isSheaf (U := op U) fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover (TopologicalSpace.Opens.mem_top x))
  refine ⟨U ⊓ V i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  have hti : resTop (V i) t = y i • resTop (V i) (s i) := ht i
  rw [res_resTop, ← res_resTop t (inf_le_right : U ⊓ V i ≤ V i), hti]
  simp only [Scheme.Modules.map_smul, res_resTop]
  exact hU i

/-- Let `a` and `c i` be sections of `L^{⊗ N}` such that the nonvanishing loci `X_{c i}` are affine
and cover `X`, and let `g` be a function on `U = X_a`. Then there are global sections `t` and `σ` of
a power of `L` with `U ⊆ X_σ` and `t = g • σ` over `U`. -/
theorem exists_ratio_of_affine_cover {N : ℕ} (a : powSections L N)
    {ι : Type u} [Finite ι] (c : ι → powSections L N)
    (U : X.Opens) (hU : nvOpen L a = U)
    (V : ι → X.Opens) (hV : ∀ i, nvOpen L (c i) = V i)
    (hcaff : ∀ i, IsAffineOpen (V i)) (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i)
    (g : Γ(X, U)) :
    ∃ (p : ℕ) (t σ : Γ(tensorPow L p, ⊤)),
      U ≤ nonvanishingOpen X (tensorPow L p) σ ∧ resTop U t = g • resTop U σ := by
  have hVle : ∀ i, V i ≤ nonvanishingOpen X _ (globalSection X _ (c i)) := fun i ↦ (hV i).ge
  choose f hf using fun i ↦ exists_resTop_eq_smul _ (globalSection X _ (c i))
    (globalSection X _ a) (hVle i)
  have hD : ∀ i, X.basicOpen (f i) = U ⊓ V i := fun i ↦ by
    rw [← hU]
    exact (nonvanishingOpen_inf_eq_basicOpen _ _ (hVle i) (f i) (hf i)).symm
  choose w hw using fun i j ↦ exists_resTop_eq_smul _ (globalSection X _ (c i))
    (globalSection X _ (c j)) (inf_le_left.trans (hVle i) : V i ⊓ V j ≤ _)
  have hfw : ∀ i j, X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (f i) =
      X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (f j) * w i j := fun i j ↦ by
    refine smul_resTop_injective _ (globalSection X _ (c i)) (inf_le_left.trans (hVle i)) ?_
    rw [← resTop_eq_smul_of_le _ inf_le_left (f i) (hf i), mul_smul, ← hw i j,
      ← resTop_eq_smul_of_le _ inf_le_right (f j) (hf j)]
  obtain ⟨K, y, hyU, hyV⟩ := Scheme.exists_numerators hcaff (fun i j ↦ by
    rw [← hV j]
    exact (DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen
      _ (globalSection X _ (c j)) (hcaff i)).isCompact) f hD w hfw g
  obtain ⟨t, ht⟩ := exists_resTop_eq_smul_of_cover hcover (U := U) y
    (fun i ↦ globalSection X _ (sectionPow L (c i) K)) (globalSection X _ (sectionPow L a K)) g
    (fun i j ↦ by
      rw [hyV i j, mul_smul]
      exact congrArg _
        (DCAG.TensorPowerTrivialize.resTop_sectionPow L (c i) (c j) (w i j) (hw i j) K).symm)
    (fun i ↦ by
      rw [resTop_eq_smul_of_le _ inf_le_right (f i ^ (K + 1))
        (DCAG.TensorPowerTrivialize.resTop_sectionPow L (c i) a (f i) (hf i) K), smul_smul,
        map_pow, hyU i])
  refine ⟨powDeg N K, t, globalSection X _ (sectionPow L a K), ?_, ht⟩
  rw [← hU]
  exact (DCAG.TensorPowerTrivialize.nonvanishingOpen_sectionPow L a K).ge

/-- A relation `t = g • σ` between global sections of `tensorPow L p` gives one between global
sections of `tensorPowModule X L p`. -/
theorem exists_tensorPow_ratio {p : ℕ} (t σ : Γ(tensorPow L p, ⊤)) {W : X.Opens}
    (g : Γ(X, W)) (hle : W ≤ nonvanishingOpen X (tensorPow L p) σ)
    (heq : resTop W t = g • resTop W σ) :
    ∃ t' σ' : Γ(tensorPowModule X L (p : ℤ), ⊤),
      W ≤ DCAG.AmpleTheory.powNonvanishingOpen X L p σ' ∧
        resTop W t' = g • resTop W σ' := by
  have hmod : (tensorPow L p : X.Modules) = tensorPowModule X L (p : ℤ) :=
    DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L p
  refine ⟨(eqToIso (C := X.Modules) hmod).hom.app ⊤ t,
    (eqToIso (C := X.Modules) hmod).hom.app ⊤ σ, ?_, ?_⟩
  · refine hle.trans (le_of_eq (TopologicalSpace.Opens.ext ?_))
    rw [coe_nonvanishingOpen, DCAG.AmpleTheory.coe_powNonvanishingOpen,
      nonvanishingLocus_congr (eqToIso (C := X.Modules) hmod) σ]
  · rw [resTop_app, resTop_app, heq, Scheme.Modules.Hom.app_smul]

/-- Let `L` be ample. Every function on the nonvanishing locus of a global section of a positive
power of `L` is a ratio of global sections of a power of `L` ([Stacks, Tag 01PW]). -/
theorem isSectionRatio_of_isAmple (hL : IsAmple X L) : IsSectionRatio X L := by
  intro n hn s g
  obtain ⟨a₀, ha₀⟩ := exists_powSections_nvLocus_eq L n s
  obtain ⟨N, a, F, c, -, -, ha, hcaff, hcover⟩ := exists_common_degree_affine_cover L hL hn a₀
  obtain ⟨p, t, σ, hle, heq⟩ := exists_ratio_of_affine_cover L a c
    (DCAG.AmpleTheory.powNonvanishingOpen X L n s)
    (TopologicalSpace.Opens.ext (by
      rw [coe_nvOpen, ha, ha₀, DCAG.AmpleTheory.coe_powNonvanishingOpen]))
    (fun i ↦ nvOpen L (c i)) (fun _ ↦ rfl) hcaff hcover g
  obtain ⟨t', σ', h1, h2⟩ := exists_tensorPow_ratio L t σ g hle heq
  exact ⟨p, t', σ', h1, h2⟩

end Glue

/-! ### Nonvanishing loci of powers -/

section PowSec

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

attribute [local implicit_reducible] tensorPow

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

omit [IsInvertibleModule X L] in
/-- The first power of a homogeneous section has the nonvanishing locus of the section. -/
theorem nvLocus_powSec_one {d : ℕ} (a : powSections L d) :
    nvLocus L (powSec L a 1) = nvLocus L a := by
  rw [powSec_succ, powSec_zero, DCAG.GradedSections.mul_def,
    DCAG.GradedSections.mulMap_id]
  exact DCAG.AmpleAffineAvoidance.nvLocus_comp_eqToHom L (Nat.zero_add d).symm a

/-- A positive power of a homogeneous section has the nonvanishing locus of the section. -/
theorem nvLocus_powSec_of_one_le {d : ℕ} (a : powSections L d) (k : ℕ) (hk : 1 ≤ k) :
    nvLocus L (powSec L a k) = nvLocus L a :=
  nvLocus_powSec L a (nvLocus_powSec_one L a) k hk

end PowSec

end DCAG.SectionExtension
