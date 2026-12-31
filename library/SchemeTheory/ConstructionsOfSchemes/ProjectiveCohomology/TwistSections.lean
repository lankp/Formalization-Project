/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/TwistSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.Basic
public import SchemeTheory.Divisors.ProjClosedSubschemeKernel

/-!
# Sections of a twist of the structure sheaf on a standard open of `Proj`

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring and let `f ∈ 𝒜 k` with `k > 0`. The localization `A[1/f]`
is graded by `ℤ`, with the fractions `a / fᵐ`, `a` homogeneous of degree `m * k + d`, in degree `d`;
this part is the module of sections of the twist `𝒪_{Proj A}(d)` over `D₊(f)`. For the polynomial
ring this gives

`Γ(D₊(T_{i₀} ⋯ T_{i_p}), 𝒪(d)) = (R[T₀, …, Tₙ, 1/(T_{i₀} ⋯ T_{i_p})])_d`

([Stacks, Tag 01XT]).

## Main definitions

* `DCAG.ProjectiveCohomology.awayGrading`: The degree `d` part of the localization `A[1/f]` of a
  graded ring at a homogeneous element of degree `k`: the fractions `a / fᵐ` whose numerator is
  homogeneous of degree `m

## Main results

* `DCAG.ProjectiveCohomology.mem_degreeZeroLocalization_twistGrading_iff`: An element of `A[1/f]`
  lies in the degree-zero localization of the shifted module `A(d)` if and only if it is a fraction
  `a / fᵐ` with `a` homogeneous of degree `m
* `DCAG.ProjectiveCohomology.sectionsTwistEquivAwayGrading`: The sections of `𝒪_{Proj A}(d)` over
  the standard open `D₊(f)` are the part of degree `d` of the localization `A[1/f]` ([Stacks, Tag
  01M6 (3)], [Stacks, Tag 01XT]).
* `DCAG.ProjectiveCohomology.coe_sectionsTwistEquivAwayGrading`: `sectionsTwistEquivAwayGrading` is
  the underlying map of an `A₍f₎`-linear equivalence, namely of the `HomogeneousLocalization.Away 𝒜
  f`-linear equivalence `associatedModuleSheafStandardOpenEquiv`.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory
open TopologicalSpace Opposite

universe u

namespace DCAG.ProjectiveCohomology

section GradedAway

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- If a power of `f` vanishes then the localization of any module away from `f` is zero. -/
theorem localizedModule_eq_zero_of_pow_eq_zero {f : A} {m : ℕ} (h : f ^ m = 0)
    (z : LocalizedModule.Away f A) : z = 0 :=
  have : Subsingleton (LocalizedModule.Away f A) :=
    LocalizedModule.subsingleton (by rw [← h]; exact ⟨m, rfl⟩)
  Subsingleton.elim _ _

variable {f : A} {k : ℕ}

/-- Multiplying a numerator of degree `m * k + d` by an element of degree `n * k` gives one of
degree `(n + m) * k + d`. -/
private theorem mul_mem_integerGrading_add_mul {x a : A} {c n m N : ℕ} {d : ℤ} (hx : x ∈ 𝒜 c)
    (hc : c = n * k) (ha : a ∈ integerGrading 𝒜 ((m * k : ℕ) + d)) (hN : n + m = N) :
    x * a ∈ integerGrading 𝒜 ((N * k : ℕ) + d) := by
  subst hc hN
  convert mul_mem_integerGrading 𝒜 hx ha using 2
  push_cast; ring

/-- The degree `d` part of the localization `A[1/f]` of a graded ring at a homogeneous element
of degree `k`, as an additive subgroup of the module localization: the fractions `a / fᵐ` whose
numerator is homogeneous of degree `m * k + d`. See also [EGA, II 2.2.7], [EGA, II 8.2.1]. -/
@[ega "II 2.2.1"]
def awayGradingAddSubgroup (hf : f ∈ 𝒜 k) (d : ℤ) :
    AddSubgroup (LocalizedModule.Away f A) where
  carrier := {z | ∃ (m : ℕ) (a : A), a ∈ integerGrading 𝒜 ((m * k : ℕ) + d) ∧
      z = LocalizedModule.mk a ⟨f ^ m, by exact ⟨m, rfl⟩⟩}
  zero_mem' := ⟨0, 0, zero_mem _, (LocalizedModule.zero_mk _).symm⟩
  add_mem' := by
    rintro x y ⟨m₁, a₁, h₁, rfl⟩ ⟨m₂, a₂, h₂, rfl⟩
    refine ⟨m₁ + m₂, f ^ m₂ * a₁ + f ^ m₁ * a₂, add_mem ?_ ?_, ?_⟩
    · convert mul_mem_integerGrading 𝒜 (SetLike.pow_mem_graded m₂ hf) h₁ using 2
      push_cast [smul_eq_mul]; ring
    · convert mul_mem_integerGrading 𝒜 (SetLike.pow_mem_graded m₁ hf) h₂ using 2
      push_cast [smul_eq_mul]; ring
    · rw [LocalizedModule.mk_add_mk]
      refine congrArg₂ _ ?_ (Subtype.ext ?_)
      · simp [Submonoid.smul_def]
      · simpa using (pow_add f m₁ m₂).symm
  neg_mem' := by
    rintro x ⟨m, a, h, rfl⟩
    exact ⟨m, -a, neg_mem h, LocalizedModule.mk_neg.symm⟩

/-- The degree `d` part of the localization `A[1/f]` of a graded ring at a homogeneous element
of degree `k`: the fractions `a / fᵐ` whose numerator is homogeneous of degree `m * k + d`. See
also [EGA, II 8.2.1]. -/
@[ega "II 2.2.1"]
def awayGrading (hf : f ∈ 𝒜 k) (d : ℤ) : Submodule ℤ (LocalizedModule.Away f A) :=
  AddSubgroup.toIntSubmodule (awayGradingAddSubgroup 𝒜 hf d)

/-- A fraction `a / fᵐ` with `a` homogeneous of degree `m * k + d` lies in the degree `d` part
of `A[1/f]`. -/
theorem mk_mem_awayGrading (hf : f ∈ 𝒜 k) {d : ℤ} {m : ℕ} {a : A}
    (ha : a ∈ integerGrading 𝒜 ((m * k : ℕ) + d)) :
    LocalizedModule.mk a (⟨f ^ m, by exact ⟨m, rfl⟩⟩ : Submonoid.powers f) ∈
      awayGrading 𝒜 hf d :=
  ⟨m, a, ha, rfl⟩

/-- A power of `f` that is homogeneous of some degree is homogeneous of the expected degree,
unless it is zero. -/
theorem pow_degree_eq (hf : f ∈ 𝒜 k) {m c : ℕ} (hm : f ^ m ∈ 𝒜 c) :
    f ^ m = 0 ∨ c = m * k := by
  classical
  by_cases h0 : f ^ m = 0
  · exact Or.inl h0
  · exact Or.inr
      (DirectSum.degree_eq_of_mem_mem 𝒜 hm (by simpa using SetLike.pow_mem_graded m hf) h0)

/-- The degree `d` part of `A[1/f]` is stable under multiplication by homogeneous fractions of
degree zero. -/
theorem smul_mem_awayGrading (hf : f ∈ 𝒜 k) (d : ℤ)
    (r : HomogeneousLocalization 𝒜 (Submonoid.powers f)) {z : LocalizedModule.Away f A}
    (hz : z ∈ awayGrading 𝒜 hf d) : r • z ∈ awayGrading 𝒜 hf d := by
  obtain ⟨m, a, ha, rfl⟩ := hz
  obtain ⟨⟨i, num, ⟨x, hden⟩, hx⟩, rfl⟩ := HomogeneousLocalization.mk_surjective r
  obtain ⟨j, hj⟩ := id hx
  obtain rfl : f ^ j = x := hj
  change Localization.mk (num : A) (⟨f ^ j, j, rfl⟩ : Submonoid.powers f) •
    LocalizedModule.mk a (⟨f ^ m, m, rfl⟩ : Submonoid.powers f) ∈ _
  rcases pow_degree_eq 𝒜 hf hden with h0 | hij
  · convert zero_mem (awayGrading 𝒜 hf d)
    exact localizedModule_eq_zero_of_pow_eq_zero h0 _
  · rw [LocalizedModule.mk_smul_mk, show (⟨f ^ j, j, rfl⟩ * ⟨f ^ m, m, rfl⟩ : Submonoid.powers f) =
      ⟨f ^ (j + m), j + m, rfl⟩ from Subtype.ext (pow_add f j m).symm]
    exact mk_mem_awayGrading 𝒜 hf (mul_mem_integerGrading_add_mul 𝒜 num.2 hij ha rfl)

/-- An element of `A[1/f]` lies in the degree-zero localization of the shifted module `A(d)` if and
only if it is a fraction `a / fᵐ` with `a` homogeneous of degree `m * k + d`. See also [EGA, II
8.2.7], [EGA, II 8.2.9]. -/
theorem mem_degreeZeroLocalization_twistGrading_iff (hf : f ∈ 𝒜 k) (d : ℤ)
    (z : LocalizedModule.Away f A) :
    z ∈ GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 d) f ↔
      z ∈ awayGrading 𝒜 hf d := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, m, hfc, a, ha, rfl⟩ := hx
      rcases pow_degree_eq 𝒜 hf (show f ^ m ∈ 𝒜 (m * c) by
        simpa using SetLike.pow_mem_graded m hfc) with h0 | hck
      · rw [localizedModule_eq_zero_of_pow_eq_zero h0 (LocalizedModule.mk a _)]
        exact zero_mem _
      · refine mk_mem_awayGrading 𝒜 hf ?_
        have he : ((m * k : ℕ) : ℤ) + d = m • (c : ℤ) + d := by
          rw [← hck, nsmul_eq_mul]; push_cast; ring
        rw [he]
        simpa using ha
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx => exact smul_mem_awayGrading 𝒜 hf d r hx
  · rintro ⟨m, a, ha, rfl⟩
    refine Submodule.subset_span ⟨k, m, hf, a, ?_, rfl⟩
    have he : m • (k : ℤ) + d = ((m * k : ℕ) : ℤ) + d := by
      rw [nsmul_eq_mul]; push_cast; ring
    simpa [he] using ha

end GradedAway

/-! ### The sections of a twist over a standard open -/

section Sections

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {k : ℕ}

/-- The sections of `𝒪_{Proj A}(d)` over the standard open `D₊(f)` are the part of degree `d` of the
localization `A[1/f]` ([Stacks, Tag 01M6 (3)], [Stacks, Tag 01XT]). -/
def sectionsTwistEquivAwayGrading (hf : f ∈ 𝒜 k) (hk : 0 < k) (d : ℤ) :
    ((twistingSheaf 𝒜 d).val.obj (op (ProjectiveSpectrum.basicOpen 𝒜 f))) ≃+
      awayGrading 𝒜 hf d where
  toFun s := ⟨((associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hf hk s :
      LocalizedModule.Away f A)),
    (mem_degreeZeroLocalization_twistGrading_iff 𝒜 hf d _).mp
      (associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hf hk s).2⟩
  invFun z := (associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hf hk).symm
    ⟨(z : LocalizedModule.Away f A),
      (mem_degreeZeroLocalization_twistGrading_iff 𝒜 hf d _).mpr z.2⟩
  left_inv s :=
    (associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hf hk).symm_apply_apply s
  right_inv z := by
    refine Subtype.ext ?_
    simp only
    rw [(associatedModuleSheafStandardOpenEquiv 𝒜
      (twistGrading (S := A) 𝒜 d) hf hk).apply_symm_apply]
  map_add' s t := by
    refine Subtype.ext ?_
    simp

/-- `sectionsTwistEquivAwayGrading` is the underlying map of an `A₍f₎`-linear equivalence, namely of
the `HomogeneousLocalization.Away 𝒜 f`-linear equivalence `associatedModuleSheafStandardOpenEquiv`.
-/
theorem coe_sectionsTwistEquivAwayGrading (hf : f ∈ 𝒜 k) (hk : 0 < k) (d : ℤ)
    (s : (twistingSheaf 𝒜 d).val.obj (op (ProjectiveSpectrum.basicOpen 𝒜 f))) :
    ((sectionsTwistEquivAwayGrading 𝒜 hf hk d s : LocalizedModule.Away f A)) =
      (associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hf hk s :
        LocalizedModule.Away f A) := rfl

end Sections

/-! ### The Čech terms of the standard cover of projective space -/

section Polynomial

variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The intersection of finitely many coordinate standard opens of `Proj R[T₀, …, Tₙ]`, in the
homogeneous spectrum. See also [EGA, II 2.3.3]. -/
theorem iInf_projectiveSpectrum_basicOpen_X {n r : ℕ} (s : Fin (r + 1) → Fin (n + 1)) :
    (⨅ j, ProjectiveSpectrum.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X (s j))) =
      ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (∏ j, MvPolynomial.X (s j)) :=
  iInf_basicOpen_eq_basicOpen_prod _ _

end Polynomial

end DCAG.ProjectiveCohomology
