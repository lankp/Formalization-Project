/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Glueing/ProjectiveLinePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Varieties.Curve.Defs

/-!
# The points of the projective line

The points of the affine line over a field are the generic point and the closed points cut out by
the monic irreducible polynomials.  The affine and the projective line over a field are infinite.

## Main definitions

* `AlgebraicGeometry.affineLineGenerator`: the monic irreducible polynomial of a closed point of the
  affine line.

## Main results

* `AlgebraicGeometry.mem_range_projectiveLinePuncturedChart_iff`: the intersection of the two charts
  is the locus where the coordinate is invertible.
* `AlgebraicGeometry.bijOn_affineLineGenerator`: the closed points of the affine line correspond to
  the monic irreducible polynomials.
* `AlgebraicGeometry.infinite_projectiveLine`: the projective line over a field is infinite.

## References

* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### The overlap of the two charts -/

section CommRing

variable (k : Type u) [CommRing k]

/-- The intersection of the two charts of the projective line is the locus `D(x)` of the first
chart. -/
@[stacks 01JE "projective_line_overlap"]
theorem mem_range_projectiveLinePuncturedChart_iff (y : Spec (.of (Polynomial k))) :
    y ∈ Set.range (projectiveLinePuncturedChart k).base ↔
      (Polynomial.X : Polynomial k) ∉ y.asIdeal := by
  exact (Set.ext_iff.1 (PrimeSpectrum.localization_away_comap_range (R := Polynomial k)
    (LaurentPolynomial k) Polynomial.X) y).trans (PrimeSpectrum.mem_basicOpen _ _)

end CommRing

/-! ### The points of a chart -/

variable {k : Type u} [Field k]

/-- An irreducible polynomial over a field is associated to a monic irreducible polynomial. -/
private theorem exists_monic_irreducible_associated {q : Polynomial k} (hq : Irreducible q) :
    ∃ p : Polynomial k, p.Monic ∧ Irreducible p ∧ Associated p q := by
  classical
  exact ⟨normalize q, Polynomial.monic_normalize hq.ne_zero,
    (normalize_associated q).symm.irreducible hq, normalize_associated q⟩

/-- Every point of the affine line over a field other than the generic point is cut out by a
monic irreducible polynomial. -/
theorem exists_monic_irreducible_asIdeal_eq_span (y : Spec (.of (Polynomial k)))
    (hy : y.asIdeal ≠ ⊥) :
    ∃ p : Polynomial k, p.Monic ∧ Irreducible p ∧ y.asIdeal = Ideal.span {p} := by
  obtain ⟨q, hq : y.asIdeal = Ideal.span {q}⟩ :=
    (IsPrincipalIdealRing.principal y.asIdeal).principal
  have hq0 : q ≠ 0 := fun h ↦ hy (hq.trans (Ideal.span_singleton_eq_bot.2 h))
  obtain ⟨p, hpm, hpi, hpq⟩ := exists_monic_irreducible_associated
    ((Ideal.span_singleton_prime hq0).mp (hq ▸ y.2)).irreducible
  exact ⟨p, hpm, hpi, hq ▸ (Ideal.span_singleton_eq_span_singleton.2 hpq.symm)⟩

open scoped Classical in
/-- The monic irreducible polynomial cutting out a point of the affine line over a field, and
zero at the generic point. -/
noncomputable def affineLineGenerator (y : Spec (.of (Polynomial k))) : Polynomial k :=
  if h : y.asIdeal = ⊥ then 0 else (exists_monic_irreducible_asIdeal_eq_span y h).choose

/-- Away from the generic point, `AlgebraicGeometry.affineLineGenerator` is a monic irreducible
generator of the prime ideal of the point. -/
theorem affineLineGenerator_spec (y : Spec (.of (Polynomial k))) (hy : y.asIdeal ≠ ⊥) :
    (affineLineGenerator y).Monic ∧ Irreducible (affineLineGenerator y) ∧
      y.asIdeal = Ideal.span {affineLineGenerator y} := by
  classical
  rw [affineLineGenerator, dite_eq_right hy]
  exact (exists_monic_irreducible_asIdeal_eq_span y hy).choose_spec

/-- `AlgebraicGeometry.affineLineGenerator` is a bijection from the points of the affine line over
a field other than the generic point onto the monic irreducible polynomials. -/
theorem bijOn_affineLineGenerator :
    Set.BijOn (affineLineGenerator (k := k)) {y | y.asIdeal ≠ ⊥}
      {p : Polynomial k | p.Monic ∧ Irreducible p} := by
  refine ⟨fun y hy ↦ ⟨(affineLineGenerator_spec y hy).1, (affineLineGenerator_spec y hy).2.1⟩,
    fun y hy z hz hyz ↦ ?_, fun p hp ↦ ?_⟩
  · refine PrimeSpectrum.ext ?_
    rw [(affineLineGenerator_spec y hy).2.2, (affineLineGenerator_spec z hz).2.2, hyz]
  · obtain ⟨hpm, hpi⟩ := hp
    let y : Spec (.of (Polynomial k)) :=
      ⟨Ideal.span {p}, (Ideal.span_singleton_prime hpi.ne_zero).2 hpi.prime⟩
    have hy : y.asIdeal ≠ ⊥ := fun h ↦ hpi.ne_zero (Ideal.span_singleton_eq_bot.1 h)
    obtain ⟨hgm, -, hgspan⟩ := affineLineGenerator_spec y hy
    exact ⟨y, hy, Polynomial.eq_of_monic_of_associated hgm hpm
      (Ideal.span_singleton_eq_span_singleton.1 hgspan.symm)⟩

/-! ### The projective line is infinite -/

/-- Given finitely many monic polynomials over a field, there is a monic irreducible polynomial
not among them. -/
theorem exists_monic_irreducible_notMem (k : Type u) [Field k] (s : Finset (Polynomial k))
    (hs : ∀ p ∈ s, p.Monic) :
    ∃ q : Polynomial k, q.Monic ∧ Irreducible q ∧ q ∉ s := by
  classical
  set P : Polynomial k := ∏ p ∈ s, p with hP
  have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ hs
  have hXPdeg : 0 < (Polynomial.X * P : Polynomial k).degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hPm.ne_zero, Polynomial.natDegree_X]
    lia
  have hdeg : 0 < (Polynomial.X * P + 1 : Polynomial k).degree := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_one]; exact hXPdeg)]
    exact hXPdeg
  obtain ⟨q₀, hq₀i, hq₀d⟩ := Polynomial.exists_irreducible_of_degree_pos hdeg
  obtain ⟨p, hpm, hpi, hpq⟩ := exists_monic_irreducible_associated hq₀i
  refine ⟨p, hpm, hpi, fun hmem ↦ hpi.not_isUnit (isUnit_of_dvd_one ?_)⟩
  have hpP : p ∣ P := hP ▸ Finset.dvd_prod_of_mem (fun p ↦ p) hmem
  simpa using dvd_sub (hpq.dvd.trans hq₀d) (hpP.mul_left Polynomial.X)

/-- There are infinitely many monic irreducible polynomials over a field. -/
theorem infinite_setOf_monic_irreducible (k : Type u) [Field k] :
    {p : Polynomial k | p.Monic ∧ Irreducible p}.Infinite := by
  intro hfin
  obtain ⟨q, hqm, hqi, hq⟩ := exists_monic_irreducible_notMem k hfin.toFinset
    (fun p hp ↦ (hfin.mem_toFinset.mp hp).1)
  exact hq (hfin.mem_toFinset.mpr ⟨hqm, hqi⟩)

/-- The affine line over a field is infinite. -/
theorem infinite_affineLine (k : Type u) [Field k] : Infinite (Spec (.of (Polynomial k))) := by
  have h1 : {y : Spec (.of (Polynomial k)) | y.asIdeal ≠ ⊥}.Infinite := by
    intro hfin
    refine infinite_setOf_monic_irreducible k ?_
    rw [← bijOn_affineLineGenerator.image_eq]
    exact hfin.image _
  exact @Infinite.of_injective _ _ h1.to_subtype Subtype.val Subtype.val_injective

/-- The projective line over a field is infinite. -/
@[stacks 01JE "projective_line_infinite"]
instance infinite_projectiveLine (k : Type u) [Field k] : Infinite (projectiveLine k) :=
  @Infinite.of_injective _ _ (infinite_affineLine k) _
    (projectiveLineXChart k).isOpenEmbedding.injective

end AlgebraicGeometry
