/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/NoetherianClosedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.DimensionTwoOpens
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Closed points of locally Noetherian schemes

## Main results

* `AlgebraicGeometry.closedPoints_nonempty`: a nonempty locally Noetherian scheme has a closed
  point.
* `AlgebraicGeometry.nonempty_inter_closedPoints_of_isClosed`: so has every nonempty closed subset.
* `AlgebraicGeometry.exists_specializes_closedPoint`: every point specializes to a closed point.

These are [Stacks, Tag 02IL].

## References

* [Stacks Project, Tag 02IL](https://stacks.math.columbia.edu/tag/02IL)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- If `x` is not a closed point, then its closure contains another point. -/
private theorem exists_mem_closure_singleton_ne {X : Type*} [TopologicalSpace X] {x : X}
    (hx : ¬ IsClosed ({x} : Set X)) : ∃ y ∈ closure ({x} : Set X), y ≠ x := by
  by_contra h
  push Not at h
  exact hx (closure_subset_iff_isClosed.mp fun y hy ↦ h y hy)

/-- Let `p < q < r` be primes of a Noetherian local ring. Every open set that
contains `p` contains a larger prime. -/
private theorem exists_lt_mem_of_isOpen {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {p q r : PrimeSpectrum R} (hpq : p < q) (hqr : q < r)
    {W : Set (PrimeSpectrum R)} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ p' ∈ W, p < p' := by
  let π := Ideal.Quotient.mk p.asIdeal
  have : IsLocalRing (R ⧸ p.asIdeal) := .of_surjective' π Ideal.Quotient.mk_surjective
  have hdim : 2 ≤ ringKrullDim (R ⧸ p.asIdeal) := by
    rw [ringKrullDim_quotient]
    let s : LTSeries (PrimeSpectrum.zeroLocus (p.asIdeal : Set R)) :=
      { length := 2
        toFun := ![⟨p, fun _ h ↦ h⟩, ⟨q, hpq.le⟩, ⟨r, (hpq.trans hqr).le⟩]
        step := Fin.forall_fin_two.mpr ⟨hpq, hqr⟩ }
    exact Order.LTSeries.length_le_krullDim s
  have hinj := PrimeSpectrum.comap_injective_of_surjective π Ideal.Quotient.mk_surjective
  have hle (P : PrimeSpectrum (R ⧸ p.asIdeal)) : p ≤ PrimeSpectrum.comap π P := fun a ha ↦ by
    simp [π, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  have hbot : PrimeSpectrum.comap π ⊥ = p := by
    ext a
    simp [π, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨P, hP, hne⟩ := (PrimeSpectrum.infinite_of_two_le_ringKrullDim _ hdim _
    (hW.preimage (PrimeSpectrum.continuous_comap π))
    ⟨⊥, Set.mem_preimage.mpr (hbot.symm ▸ hpW)⟩).exists_notMem_finset {⊥}
  refine ⟨_, hP, (hle P).lt_of_ne fun h ↦ hne ?_⟩
  exact Finset.mem_singleton.mpr (hinj (h.symm.trans hbot.symm))

/-- Let `x`, `y` and `z` be distinct points of a locally Noetherian scheme such that `x` specializes
to `y` and `y` to `z`. Every neighbourhood of `x` contains another point of the closure of `x`. -/
private theorem exists_mem_ne_of_specializes {X : Scheme.{u}} [IsLocallyNoetherian X] {x y z : X}
    (hxy : x ⤳ y) (hyz : y ⤳ z) (hne : x ≠ y) (hne' : y ≠ z) {U : Set X} (hU : IsOpen U)
    (hx : x ∈ U) : ∃ x' ∈ U, x' ≠ x ∧ x ⤳ x' := by
  have hf := (X.fromSpecStalk z).isEmbedding
  have hrange : ∀ {w}, w ⤳ z → w ∈ Set.range (X.fromSpecStalk z) := fun h ↦ by
    rwa [Scheme.range_fromSpecStalk]
  obtain ⟨p, rfl⟩ := hrange (hxy.trans hyz)
  obtain ⟨q, rfl⟩ := hrange hyz
  obtain ⟨r, hr⟩ := hrange (specializes_refl z)
  have hlt : ∀ {a b : PrimeSpectrum (X.presheaf.stalk z)}, X.fromSpecStalk z a ⤳
      X.fromSpecStalk z b → X.fromSpecStalk z a ≠ X.fromSpecStalk z b → a < b := fun h h' ↦
    ((PrimeSpectrum.le_iff_specializes _ _).mpr (hf.isInducing.specializes_iff.mp h)).lt_of_ne
      fun e ↦ h' (congrArg _ e)
  obtain ⟨p', hp', hlt'⟩ := exists_lt_mem_of_isOpen (hlt hxy hne)
    (hlt (b := r) (by rwa [hr]) (by rwa [hr])) (hU.preimage hf.continuous) hx
  exact ⟨_, hp', fun h ↦ hlt'.ne (hf.injective h).symm,
    ((PrimeSpectrum.le_iff_specializes _ _).mp hlt'.le).map hf.continuous⟩

/-- Every point of a scheme specializes to a point that is closed in an affine open. -/
private theorem exists_specializes_isAffineOpen (X : Scheme.{u}) (z : X) :
    ∃ (U : X.Opens) (x : X), z ⤳ x ∧ x ∈ U ∧ ∀ y ∈ U, x ⤳ y → y = x := by
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  have : T0Space U.1 := Topology.IsEmbedding.subtypeVal.t0Space
  have : CompactSpace U.1 := isCompact_iff_compactSpace.mp hU.isCompact
  obtain ⟨x, hx, hxc⟩ := isClosed_closure.exists_closed_singleton
    (S := closure {(⟨z, hzU⟩ : U.1)}) ⟨_, subset_closure rfl⟩
  refine ⟨U, x, (specializes_iff_mem_closure.mpr hx).map continuous_subtype_val, x.2,
    fun y hy hxy ↦ ?_⟩
  have := specializes_iff_mem_closure.mp (Topology.IsInducing.subtypeVal.specializes_iff.mp
    (show (x : X) ⤳ (⟨y, hy⟩ : U.1) from hxy))
  exact congrArg Subtype.val (hxc.closure_eq ▸ this)

/-- Every nonempty closed subset of a locally Noetherian scheme contains a closed point ([Stacks,
Tag 02IL], [EGA, IV 5.1.11]). -/
@[stacks 02IL "nonempty closed subset", ega "IV 5.1.11"]
theorem nonempty_inter_closedPoints_of_isClosed (X : Scheme.{u}) [IsLocallyNoetherian X]
    {Z : Set X} (hZ : Z.Nonempty) (hZ' : IsClosed Z) :
    (Z ∩ closedPoints X).Nonempty := by
  obtain ⟨z, hz⟩ := hZ
  obtain ⟨U, x, hzx, hxU, hx⟩ := exists_specializes_isAffineOpen X z
  have hxZ := hzx.mem_closed hZ' hz
  by_cases hxc : IsClosed ({x} : Set X)
  · exact ⟨x, hxZ, mem_closedPoints_iff.mpr hxc⟩
  obtain ⟨y, hy, hyx⟩ := exists_mem_closure_singleton_ne hxc
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  refine ⟨y, hxy.mem_closed hZ' hxZ, mem_closedPoints_iff.mpr (by_contra fun hyc ↦ ?_)⟩
  obtain ⟨w, hw, hwy⟩ := exists_mem_closure_singleton_ne hyc
  obtain ⟨x', hx', hne, hxx'⟩ := exists_mem_ne_of_specializes hxy
    (specializes_iff_mem_closure.mpr hw) hyx.symm hwy.symm U.2 hxU
  exact hne (hx x' hx' hxx')

/-- A nonempty locally Noetherian scheme has a closed point ([Stacks, Tag 02IL]). -/
@[stacks 02IL "nonempty scheme"]
theorem closedPoints_nonempty (X : Scheme.{u}) [IsLocallyNoetherian X] [Nonempty X] :
    (closedPoints X).Nonempty :=
  (nonempty_inter_closedPoints_of_isClosed X Set.univ_nonempty isClosed_univ).mono
    Set.inter_subset_right

/-- Every point of a locally Noetherian scheme specializes to a closed point. -/
@[stacks 02IL "closed specialization"]
theorem exists_specializes_closedPoint (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X) :
    ∃ y ∈ closedPoints X, Specializes x y := by
  obtain ⟨y, ⟨hyclosure, hyclosed⟩⟩ := nonempty_inter_closedPoints_of_isClosed X
    ⟨x, subset_closure (Set.mem_singleton x)⟩ isClosed_closure
  exact ⟨y, hyclosed, specializes_iff_mem_closure.mpr hyclosure⟩

end AlgebraicGeometry
