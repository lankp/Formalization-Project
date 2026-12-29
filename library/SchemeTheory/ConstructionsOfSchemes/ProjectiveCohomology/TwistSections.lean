/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/TwistSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
import SchemeTheory.Divisors.ProjClosedSubschemeKernel
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of a twist of the structure sheaf on a standard open of `Proj`

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring and let `f ∈ 𝒜 k` be homogeneous of degree `k > 0`.
This file identifies the sections of the twist `𝒪_{Proj A}(d)` over the standard open `D₊(f)`
with the degree-`d` part of the localization `A[1/f]`, and shows that the family of degree
parts really is a grading of `A[1/f]` by `ℤ`.

The degree-`d` part is described concretely: it consists of the *single* fractions `a / fᵐ` with
`a` homogeneous of degree `m * k + d`. That this set of fractions is already closed under
addition and under multiplication by degree-zero fractions — so that no sums have to be taken —
is the content of the comparison with
`AlgebraicGeometry.ProjectiveSpectrum.Proj.GradedModuleDegreeZeroLocalization`, which is defined
as the span of those fractions.

Specialized to the polynomial ring `A = R[T₀, …, Tₙ]` and to `f = T_{i₀} ⋯ T_{i_p}` a product of
homogeneous coordinates, this is the identification

`Γ(D₊(T_{i₀} ⋯ T_{i_p}), 𝒪(d)) = (R[T₀, …, Tₙ, 1/(T_{i₀} ⋯ T_{i_p})])_d`

of the Čech term appearing in the proof of [Stacks, Tag 01XT]. The standard open is the
intersection of the coordinate charts `D₊(T_{i_j})`, by
`DCAG.ProjectiveCohomology.iInf_basicOpen_eq_basicOpen_prod`.

## Main definitions

* `DCAG.ProjectiveCohomology.awayGrading`: the degree-`d` part of `A[1/f]`, as the set of
  fractions `a / fᵐ` with `a` homogeneous of degree `m * k + d`.

## Main results

* `DCAG.ProjectiveCohomology.mem_degreeZeroLocalization_twistGrading_iff`: the span defining
  `A(d)₍f₎` is already the explicit set of fractions.
* `DCAG.ProjectiveCohomology.sectionsTwistEquivAwayGrading`: **the sections of `𝒪(d)` over
  `D₊(f)` are the degree-`d` part of `A[1/f]`.**
* `DCAG.ProjectiveCohomology.coe_sectionsTwistEquivAwayGrading`: that identification is the
  underlying map of the `A₍f₎`-linear equivalence `associatedModuleSheafStandardOpenEquiv`.

The Laurent monomial basis of `R[T₀, …, Tₙ, 1/(T_{i₀} ⋯ T_{i_p})]`, its `ℤ^{n+1}`-graded
description, is `DCAG.PartialLaurent.basisProdX`.

## Implementation notes

The degree parts are `AddSubgroup`s of the module localization `LocalizedModule.Away f A`,
packaged as `Submodule ℤ` by `AddSubgroup.toIntSubmodule` so that the family has the same shape
as `AlgebraicGeometry.ProjectiveSpectrum.Proj.integerGrading` and is eligible to carry a
`DirectSum.Decomposition`. `LocalizedModule.Away f A` rather than `Localization.Away f` is used
because that is where `GradedModuleDegreeZeroLocalization` lives.

Two degenerate cases have to be carried through. A homogeneous element can lie in two different
graded pieces only if it is zero, and a power of `f` can be zero, in which case the localization
is the zero module; `localizedModule_eq_zero_of_pow_eq_zero` disposes of that branch.

`AlgebraicGeometry.ProjectiveSpectrum.Proj.mul_mem_integerGrading` comes from the private import
`SchemeTheory.Divisors.ProjClosedSubschemeKernel`. Its natural home is
`SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist`, where `integerGrading` is defined.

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
numerator is homogeneous of degree `m * k + d`. -/
@[ega "II 2.2.1", ega "II 2.2.7" "partial, special case", ega "II 8.2.1" "special case"]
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
of degree `k`: the fractions `a / fᵐ` whose numerator is homogeneous of degree `m * k + d`. -/
@[ega "II 2.2.1", ega "II 8.2.1" "special case"]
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

/-- **The span defining the degree-`d` part is already the set of single fractions.**
An element of `A[1/f]` lies in the degree-zero localization of the shifted module `A(d)` exactly
when it is a fraction `a / fᵐ` with `a` homogeneous of degree `m * k + d`. -/
@[ega "II 8.2.7" "partial", ega "II 8.2.9" "partial"]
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
    | smul r x _ hx =>
      obtain ⟨m, a, ha, rfl⟩ := hx
      obtain ⟨⟨i, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective r
      have hden' : ∃ j, f ^ j = (den : A) := hden
      obtain ⟨j, hj⟩ := hden'
      have hsmul : HomogeneousLocalization.mk
            (⟨i, num, den, hden⟩ : HomogeneousLocalization.NumDenSameDeg 𝒜
              (Submonoid.powers f)) •
            LocalizedModule.mk a (⟨f ^ m, by exact ⟨m, rfl⟩⟩ : Submonoid.powers f) =
          Localization.mk (num : A) (⟨(den : A), hden⟩ : Submonoid.powers f) •
            LocalizedModule.mk a (⟨f ^ m, by exact ⟨m, rfl⟩⟩ : Submonoid.powers f) := rfl
      rw [hsmul]
      rcases pow_degree_eq 𝒜 hf (show f ^ j ∈ 𝒜 i by rw [hj]; exact den.2) with h0 | hik
      · convert zero_mem (awayGrading 𝒜 hf d)
        exact localizedModule_eq_zero_of_pow_eq_zero h0 _
      · have hval : Localization.mk (num : A) (⟨(den : A), hden⟩ : Submonoid.powers f) •
              LocalizedModule.mk a (⟨f ^ m, by exact ⟨m, rfl⟩⟩ : Submonoid.powers f) =
            LocalizedModule.mk ((num : A) * a)
              (⟨f ^ (j + m), by exact ⟨j + m, rfl⟩⟩ : Submonoid.powers f) := by
          rw [LocalizedModule.mk_smul_mk]
          refine congrArg₂ _ (by simp [smul_eq_mul]) (Subtype.ext ?_)
          simpa [← hj] using (pow_add f j m).symm
        rw [hval]
        refine mk_mem_awayGrading 𝒜 hf ?_
        exact mul_mem_integerGrading_add_mul 𝒜 num.2 hik ha rfl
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

/-- **The sections of `𝒪_{Proj A}(d)` over the standard open `D₊(f)` are the degree-`d` part of
the localization `A[1/f]`.** This is the identification of the Čech terms in the proof of
[Stacks, Tag 01XT]; it is [Stacks, Tag 01M6] part (3) for the shifted module `A(d)`, combined
with the description of the degree-`d` part as single fractions. -/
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

/-- **`sectionsTwistEquivAwayGrading` is the underlying map of an `A₍f₎`-linear equivalence**,
namely of the `HomogeneousLocalization.Away 𝒜 f`-linear equivalence
`associatedModuleSheafStandardOpenEquiv`. -/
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

/-- An intersection of finitely many coordinate standard opens of `Proj R[T₀, …, Tₙ]`, read in
the homogeneous spectrum rather than in the scheme. -/
@[ega "II 2.3.3" "special case"]
theorem iInf_projectiveSpectrum_basicOpen_X {n r : ℕ} (s : Fin (r + 1) → Fin (n + 1)) :
    (⨅ j, ProjectiveSpectrum.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X (s j))) =
      ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (∏ j, MvPolynomial.X (s j)) :=
  iInf_basicOpen_eq_basicOpen_prod _ _

end Polynomial

end DCAG.ProjectiveCohomology

end
