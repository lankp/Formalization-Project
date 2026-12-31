/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleFiniteAvoidance/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Preliminaries.CommutativeAlgebra.DirectSum.ExternalGrading
public import Preliminaries.CommutativeAlgebra.GradedSections.Avoidance
public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# A section that vanishes at no point of a finite set

Let `L` be an invertible module on a scheme `X` and `Γ_*(X, L) = ⨁_{n ≥ 0} Γ(X, L^{⊗ n})`. Graded
prime avoidance in this ring gives one homogeneous element that vanishes at no point of a given
finite set.

## Main definitions

* `DCAG.AmpleFiniteAvoidance.nvLocus`, `DCAG.AmpleFiniteAvoidance.nvOpen`: the nonvanishing locus
  `X_s` of a homogeneous element `s`, as a set and as an open set.
* `DCAG.AmpleFiniteAvoidance.sectionsIdeal`: the ideal of the elements whose homogeneous components
  have nonvanishing locus in a given set `T`.
* `DCAG.AmpleFiniteAvoidance.vanishIdeal`: the ideal of the elements that vanish at a point.

## Main results

* `DCAG.AmpleFiniteAvoidance.isPrime_vanishIdeal`: the ideal of a point is prime if some homogeneous
  element does not vanish there.
* `DCAG.AmpleFiniteAvoidance.exists_homogeneous_forall_mem_nvLocus`: if every point of a finite set
  `E` lies in some `X_s ⊆ T` with `s` of positive degree, then one such `X_s` contains `E`.

## References

* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 00JS](https://stacks.math.columbia.edu/tag/00JS)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DirectSum
open CategoryTheory.MonoidalCategory (tensorPow)
open DCAG.Ample DCAG.GradedSections DCAG.SectionProduct

universe u

namespace DCAG.AmpleFiniteAvoidance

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

/-! ### The grading of the section ring -/

/-- The grading of the section ring `Γ_*(X, L)`. -/
abbrev grading : ℕ → AddSubgroup (sectionRing L) :=
  DCAG.ExternalGrading.summand (powSections L)

/-! ### Nonvanishing loci of homogeneous elements -/

/-- The nonvanishing locus of a homogeneous element of the section ring. -/
def nvLocus {n : ℕ} (s : powSections L n) : Set X :=
  nonvanishingLocus (tensorPow L n) (globalSection X _ s)

/-- The nonvanishing locus of the zero section is empty. -/
@[simp] theorem nvLocus_zero (n : ℕ) : nvLocus L (0 : powSections L n) = ∅ := by
  rw [nvLocus, show globalSection X (tensorPow L n)
    (0 : powSections L n) = 0 from map_zero _, nonvanishingLocus_zero]

/-- `X_{s + t} ⊆ X_s ∪ X_t`. -/
theorem nvLocus_add_subset {n : ℕ} (s t : powSections L n) :
    nvLocus L (s + t) ⊆ nvLocus L s ∪ nvLocus L t := by
  rw [nvLocus, show globalSection X (tensorPow L n) (s + t) =
    globalSection X _ s + globalSection X _ t from map_add _ s t]
  exact nonvanishingLocus_add_subset _ _ _

/-- `X_{st} ⊆ X_t`. -/
theorem nvLocus_mul_subset_right {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    nvLocus L (DCAG.GradedSections.mul s t) ⊆ nvLocus L t :=
  nonvanishingLocus_mul_subset_right L n m s t

variable [IsInvertibleModule X L]

/-- The nonvanishing locus of a homogeneous element of the section ring, as an open set. -/
def nvOpen {n : ℕ} (s : powSections L n) : X.Opens :=
  DCAG.NonvanishingOpen.nonvanishingOpen X (tensorPow L n)
    (globalSection X _ s)

/-- The underlying set of `nvOpen L s` is `nvLocus L s`. -/
@[simp] theorem coe_nvOpen {n : ℕ} (s : powSections L n) :
    (nvOpen L s : Set X) = nvLocus L s :=
  DCAG.NonvanishingOpen.coe_nonvanishingOpen X _ _

/-- `X_{st} = X_s ∩ X_t`. -/
theorem nvLocus_mul {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    nvLocus L (DCAG.GradedSections.mul s t) = nvLocus L s ∩ nvLocus L t :=
  nonvanishingLocus_mul L n m s t

/-! ### The ideal of sections confined to a subset -/

/-- The additive monoid of the elements of `Γ_*(X, L)` whose homogeneous components have
nonvanishing locus in `T`. -/
def sectionsAddSubmonoid (T : Set X) : AddSubmonoid (sectionRing L) where
  carrier := {f | ∀ n, nvLocus L (f n) ⊆ T}
  zero_mem' n := by
    rw [show (0 : sectionRing L) n = 0 from rfl, nvLocus_zero]
    exact Set.empty_subset T
  add_mem' {f g} hf hg n := by
    rw [DFinsupp.add_apply]
    exact (nvLocus_add_subset L _ _).trans (Set.union_subset (hf n) (hg n))

omit [IsInvertibleModule X L] in
/-- A homogeneous element is in `sectionsAddSubmonoid L T` if its nonvanishing locus is in `T`. -/
theorem of_mem_sectionsAddSubmonoid {T : Set X} {j : ℕ} {b : powSections L j}
    (hb : nvLocus L b ⊆ T) : DirectSum.of (powSections L) j b ∈ sectionsAddSubmonoid L T := by
  intro n
  by_cases h : n = j
  · subst h
    rwa [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne j n b h, nvLocus_zero]
    exact Set.empty_subset T

omit [IsInvertibleModule X L] in
/-- The product of an element of `Γ_*(X, L)` and one of `sectionsAddSubmonoid L T` is in
`sectionsAddSubmonoid L T`. -/
theorem mul_mem_sectionsAddSubmonoid {T : Set X} (c : sectionRing L) {f : sectionRing L}
    (hf : f ∈ sectionsAddSubmonoid L T) : c * f ∈ sectionsAddSubmonoid L T := by
  classical
  rw [← DirectSum.sum_support_of f, Finset.mul_sum]
  refine AddSubmonoid.sum_mem _ fun j _ ↦ ?_
  induction c using DirectSum.induction_on with
  | zero => rw [zero_mul]; exact AddSubmonoid.zero_mem _
  | of i a =>
    rw [DirectSum.of_mul_of, DCAG.GradedSections.gMul_def]
    exact of_mem_sectionsAddSubmonoid L ((nvLocus_mul_subset_right L a (f j)).trans (hf j))
  | add c d hc hd => rw [add_mul]; exact AddSubmonoid.add_mem _ hc hd

/-- The ideal of the elements of `Γ_*(X, L)` whose homogeneous components have nonvanishing locus in
`T`. -/
def sectionsIdeal (T : Set X) : Ideal (sectionRing L) where
  __ := sectionsAddSubmonoid L T
  smul_mem' c _ hf := mul_mem_sectionsAddSubmonoid L c hf

variable {L}

omit [IsInvertibleModule X L] in
/-- A homogeneous element `s` is in `sectionsIdeal L T` if and only if `X_s ⊆ T`. -/
theorem of_mem_sectionsIdeal_iff {T : Set X} {n : ℕ} {s : powSections L n} :
    DirectSum.of (powSections L) n s ∈ sectionsIdeal L T ↔ nvLocus L s ⊆ T := by
  classical
  exact ⟨fun h ↦ by simpa only [DirectSum.of_eq_same] using h n, of_mem_sectionsAddSubmonoid L⟩

omit [IsInvertibleModule X L] in
/-- The ideal `sectionsIdeal L T` is homogeneous. -/
theorem sectionsIdeal_isHomogeneous (T : Set X) :
    (sectionsIdeal L T).IsHomogeneous (grading L) := by
  intro i f hf
  rw [DCAG.ExternalGrading.coe_decompose_apply]
  exact of_mem_sectionsIdeal_iff.mpr (hf i)

/-! ### The prime of sections vanishing at a point -/

/-- The ideal of the elements of `Γ_*(X, L)` that vanish at `x`. -/
abbrev vanishIdeal (L : X.Modules) [IsInvertibleModule X L] (x : X) : Ideal (sectionRing L) :=
  sectionsIdeal L {x}ᶜ

/-- A homogeneous element `s` is in `vanishIdeal L x` if and only if `x ∉ X_s`. -/
theorem of_mem_vanishIdeal_iff {x : X} {n : ℕ} {s : powSections L n} :
    DirectSum.of (powSections L) n s ∈ vanishIdeal L x ↔ x ∉ nvLocus L s := by
  rw [of_mem_sectionsIdeal_iff, Set.subset_compl_singleton_iff]

/-- The ideal `vanishIdeal L x` is prime if some homogeneous element does not vanish at `x`. -/
theorem isPrime_vanishIdeal {x : X}
    (hx : ∃ (n : ℕ) (s : powSections L n), x ∈ nvLocus L s) :
    (vanishIdeal L x).IsPrime := by
  obtain ⟨n₀, s₀, hs₀⟩ := hx
  refine (sectionsIdeal_isHomogeneous {x}ᶜ).isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro htop
    exact (of_mem_vanishIdeal_iff.mp (htop ▸ Submodule.mem_top)) hs₀
  · rintro f g ⟨i, hi⟩ ⟨j, hj⟩ hfg
    obtain ⟨a, rfl⟩ := DCAG.ExternalGrading.mem_summand_iff.mp hi
    obtain ⟨b, rfl⟩ := DCAG.ExternalGrading.mem_summand_iff.mp hj
    rw [DirectSum.of_mul_of, DCAG.GradedSections.gMul_def] at hfg
    rw [of_mem_vanishIdeal_iff] at hfg
    rw [of_mem_vanishIdeal_iff, of_mem_vanishIdeal_iff]
    rw [nvLocus_mul] at hfg
    exact (not_and_or.mp fun h ↦ hfg h).imp id id

/-! ### Prime avoidance -/

variable (L)

/-- Let `E` be a finite set and `T` a set of points of `X`. If every point of `E` lies in some `X_s
⊆ T` with `s` homogeneous of positive degree, then `E` lies in one such `X_s`. -/
theorem exists_homogeneous_forall_mem_nvLocus {E : Set X} (hE : E.Finite) (T : Set X)
    (hcov : ∀ x ∈ E, ∃ (n : ℕ) (s : powSections L n), 1 ≤ n ∧ x ∈ nvLocus L s ∧
      nvLocus L s ⊆ T) :
    ∃ (d : ℕ) (a : powSections L d), 1 ≤ d ∧ E ⊆ nvLocus L a ∧ nvLocus L a ⊆ T := by
  classical
  set I : Ideal (sectionRing L) :=
    sectionsIdeal L T ⊓ (HomogeneousIdeal.irrelevant (grading L)).toIdeal with hI
  -- each chosen witness lies in `I` and outside `𝔭_x`
  have hwit : ∀ x ∈ E, ∃ y : sectionRing L, y ∈ I ∧ y ∉ vanishIdeal L x := by
    intro x hx
    obtain ⟨n, s, hn, hxs, hsT⟩ := hcov x hx
    refine ⟨DirectSum.of (powSections L) n s, ⟨of_mem_sectionsIdeal_iff.mpr hsT,
      DCAG.ExternalGrading.of_mem_irrelevant (by lia) s⟩, ?_⟩
    rw [of_mem_vanishIdeal_iff]
    exact fun h ↦ h hxs
  obtain ⟨d, y, hd, hyd, hyI, hy⟩ :=
    DCAG.GradedAvoidance.exists_homogeneous_pos_forall_notMem (grading L)
      (fun x : X ↦ vanishIdeal L x) hE.toFinset
      (fun x _ ↦ sectionsIdeal_isHomogeneous _)
      (fun x hx ↦ isPrime_vanishIdeal
        (by obtain ⟨n, s, -, hxs, -⟩ := hcov x (hE.mem_toFinset.mp hx); exact ⟨n, s, hxs⟩))
      I ((sectionsIdeal_isHomogeneous T).inf
        (HomogeneousIdeal.irrelevant (grading L)).isHomogeneous)
      inf_le_right
      (fun x hx ↦ by
        obtain ⟨y, hyI, hy⟩ := hwit x (hE.mem_toFinset.mp hx)
        exact fun hle ↦ hy (hle hyI))
  obtain ⟨a, rfl⟩ := DCAG.ExternalGrading.mem_summand_iff.mp hyd
  refine ⟨d, a, hd, fun x hx ↦ ?_, of_mem_sectionsIdeal_iff.mp hyI.1⟩
  by_contra hxa
  exact hy x (hE.mem_toFinset.mpr hx) (of_mem_vanishIdeal_iff.mpr hxa)

end DCAG.AmpleFiniteAvoidance
