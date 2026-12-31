/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/LaurentCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Preliminaries.Tags.StacksAttribute

/-!
# Laurent monomials and the twists of the structure sheaf of projective space

The sections of `𝒪(d)` on the open `D₊(∏_{i ∈ S} Tᵢ)` of `ℙⁿ_R` are the elements of degree `d` of
`R[T₀, …, Tₙ][1/∏_{i ∈ S} Tᵢ]`, a free `R`-module on the Laurent monomials of degree `d` whose
exponents outside `S` are nonnegative.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.laurentMonomials`: the exponents of these monomials.
* `DCAG.ProjectiveSpace.Cohomology.twistChart`: the free `R`-module on them.
* `DCAG.ProjectiveSpace.Cohomology.twistChartEmptyLinearEquiv`: for `S = ∅` and `0 ≤ d`, this is the
  module of homogeneous polynomials of degree `d`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.twistChart_iInf_singleton`: for `n > 0` the intersection of the
  modules for the sets `{i}` is the module for `∅`.
* `DCAG.ProjectiveSpace.Cohomology.twistChart_eq_bot_of_neg`: for `S = ∅` and `d < 0` the module is
  zero.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open Finsupp

universe u

namespace DCAG.ProjectiveSpace.Cohomology

variable (R : Type u) [CommRing R] {n : ℕ}

/-- The exponents of the Laurent monomials in `T₀, …, Tₙ` of degree `d` whose exponents outside `S`
are nonnegative. -/
def laurentMonomials (n : ℕ) (d : ℤ) (S : Set (Fin (n + 1))) : Set (Fin (n + 1) → ℤ) :=
  {e | (∑ i, e i) = d ∧ ∀ i ∉ S, 0 ≤ e i}

variable {R}

/-- A vector is in `laurentMonomials n d S` if and only if its entries sum to `d` and those outside
`S` are nonnegative. -/
@[simp]
theorem mem_laurentMonomials {d : ℤ} {S : Set (Fin (n + 1))} {e : Fin (n + 1) → ℤ} :
    e ∈ laurentMonomials n d S ↔ (∑ i, e i) = d ∧ ∀ i ∉ S, 0 ≤ e i :=
  Iff.rfl

/-- Inverting more variables allows more monomials. -/
theorem laurentMonomials_mono {d : ℤ} {S T : Set (Fin (n + 1))} (h : S ⊆ T) :
    laurentMonomials n d S ⊆ laurentMonomials n d T :=
  fun _ he => ⟨he.1, fun i hi => he.2 i fun hiS => hi (h hiS)⟩

/-- For the set of all indices, the condition is that the entries sum to `d`. -/
@[simp]
theorem laurentMonomials_univ (n : ℕ) (d : ℤ) :
    laurentMonomials n d Set.univ = {e : Fin (n + 1) → ℤ | (∑ i, e i) = d} := by
  ext e
  simp [laurentMonomials]

/-- For the empty set, the condition is that the entries are nonnegative and sum to `d`. -/
theorem laurentMonomials_empty (n : ℕ) (d : ℤ) :
    laurentMonomials n d (∅ : Set (Fin (n + 1))) =
      {e : Fin (n + 1) → ℤ | (∑ i, e i) = d ∧ ∀ i, 0 ≤ e i} := by
  ext e
  simp [laurentMonomials]

/-- For `n > 0`, an exponent which is allowed for every set `{i}` is allowed for the empty set. -/
theorem iInter_laurentMonomials_singleton (n : ℕ) (hn : 0 < n) (d : ℤ) :
    ⋂ i : Fin (n + 1), laurentMonomials n d {i} = laurentMonomials n d (∅ : Set (Fin (n + 1))) := by
  ext e
  simp only [Set.mem_iInter, mem_laurentMonomials, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    not_false_eq_true, forall_const]
  refine ⟨fun h => ⟨(h 0).1, fun i => ?_⟩, fun h i => ⟨h.1, fun j _ => h.2 j⟩⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j ≠ i := by
    rcases eq_or_ne i 0 with hi | hi
    · exact ⟨⟨1, by lia⟩, by simp [hi, Fin.ext_iff]⟩
    · exact ⟨0, fun h => hi h.symm⟩
  exact (h j).2 i (Ne.symm hj)

variable (R)

/-- The free `R`-module on the Laurent monomials of degree `d` whose exponents outside `S` are
nonnegative, as a submodule of the module of all Laurent polynomials. -/
def twistChart (n : ℕ) (d : ℤ) (S : Set (Fin (n + 1))) :
    Submodule R ((Fin (n + 1) → ℤ) →₀ R) :=
  Finsupp.supported R R (laurentMonomials n d S)

variable {R}

/-- An element lies in the chart exactly when its support consists of allowed monomials. -/
theorem mem_twistChart {d : ℤ} {S : Set (Fin (n + 1))} {x : (Fin (n + 1) → ℤ) →₀ R} :
    x ∈ twistChart R n d S ↔ ↑x.support ⊆ laurentMonomials n d S :=
  Iff.rfl

/-- The module `twistChart R n d S` increases with `S`. -/
@[gcongr]
theorem twistChart_mono {d : ℤ} {S T : Set (Fin (n + 1))} (h : S ⊆ T) :
    twistChart R n d S ≤ twistChart R n d T :=
  Finsupp.supported_mono (laurentMonomials_mono h)

/-- An intersection of the modules `twistChart R n d (S j)` is the free module on the monomials
allowed for every `S j`. -/
theorem twistChart_iInf {ι : Type*} (n : ℕ) (d : ℤ) (S : ι → Set (Fin (n + 1))) :
    ⨅ j, twistChart R n d (S j) =
      Finsupp.supported R R (⋂ j, laurentMonomials n d (S j)) :=
  (Finsupp.supported_iInter _).symm

/-- For `n > 0`, a Laurent polynomial of degree `d` which is allowed for every set `{i}` is a
polynomial. -/
theorem twistChart_iInf_singleton (n : ℕ) (hn : 0 < n) (d : ℤ) :
    ⨅ i : Fin (n + 1), twistChart R n d {i} = twistChart R n d (∅ : Set (Fin (n + 1))) := by
  rw [twistChart_iInf, iInter_laurentMonomials_singleton n hn d, twistChart]

/-- There is no nonzero polynomial of negative degree. -/
theorem twistChart_eq_bot_of_neg (n : ℕ) {d : ℤ} (hd : d < 0) :
    twistChart R n d (∅ : Set (Fin (n + 1))) = ⊥ := by
  have hempty : laurentMonomials n d (∅ : Set (Fin (n + 1))) = ∅ := by
    rw [laurentMonomials_empty]
    refine Set.eq_empty_iff_forall_notMem.2 fun e he => ?_
    exact absurd (he.1 ▸ Finset.sum_nonneg fun i _ => he.2 i) (not_le.2 hd)
  rw [twistChart, hempty, Finsupp.supported_empty]

/-- For `0 ≤ d`, the exponents allowed for the empty set are those of the monomials of degree `d` of
`R[T₀, …, Tₙ]`. -/
def laurentMonomialsEmptyEquiv (n : ℕ) {d : ℤ} (hd : 0 ≤ d) :
    laurentMonomials n d (∅ : Set (Fin (n + 1))) ≃
      {m : Fin (n + 1) →₀ ℕ | m.degree = d.toNat} where
  toFun e :=
    ⟨Finsupp.equivFunOnFinite.symm fun i => (e.1 i).toNat, by
      change (Finsupp.equivFunOnFinite.symm fun i => (e.1 i).toNat).degree = d.toNat
      rw [Finsupp.degree_eq_sum]
      change (∑ i, (e.1 i).toNat) = d.toNat
      have he := mem_laurentMonomials.1 e.2
      have key : ((∑ i, (e.1 i).toNat : ℕ) : ℤ) = d := by
        rw [Nat.cast_sum]
        exact Eq.trans
          (Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (he.2 i (by simp))) he.1
      lia⟩
  invFun m :=
    ⟨fun i => ((m.1 i : ℕ) : ℤ), by
      refine ⟨?_, fun i _ => Int.natCast_nonneg _⟩
      change (∑ i, ((m.1 i : ℕ) : ℤ)) = d
      rw [← Nat.cast_sum]
      have hm' : m.1.degree = d.toNat := m.2
      rw [Finsupp.degree_eq_sum] at hm'
      rw [hm', Int.toNat_of_nonneg hd]⟩
  left_inv e :=
    Subtype.ext (funext fun i =>
      Int.toNat_of_nonneg ((mem_laurentMonomials.1 e.2).2 i (by simp)))
  right_inv m := Subtype.ext (Finsupp.ext fun i => by
    change (((m.1 i : ℕ) : ℤ)).toNat = m.1 i
    simp)

/-- For `0 ≤ d`, the module for the empty set is the module of homogeneous polynomials of degree `d`
in `T₀, …, Tₙ`. -/
def twistChartEmptyLinearEquiv (n : ℕ) {d : ℤ} (hd : 0 ≤ d) :
    twistChart R n d (∅ : Set (Fin (n + 1))) ≃ₗ[R]
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d.toNat :=
  (Finsupp.supportedEquivFinsupp _).trans
    ((Finsupp.domLCongr (laurentMonomialsEmptyEquiv n hd)).trans
      ((AddMonoidAlgebra.supportedEquivFinsupp (R := R) (S := R) _).symm.trans
        (LinearEquiv.ofEq _ _
          (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
            (Fin (n + 1)) R d.toNat).symm)))

end DCAG.ProjectiveSpace.Cohomology

end
