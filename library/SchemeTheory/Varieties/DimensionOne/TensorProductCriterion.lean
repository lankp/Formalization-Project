/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/DimensionOne/TensorProductCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.IntermediateRingNoetherian
public import Preliminaries.CommutativeAlgebra.Valuation.Criteria
public import Preliminaries.MoreOnAlgebra.Etale.IndEtaleFibres
public import Preliminaries.Tags.StacksAttribute

/-!
# A criterion for gluing one-dimensional rings

Let `A` and `B` be subrings of a field `K`, where `A` is Noetherian of dimension one and has
fraction field `K`. The multiplication map `A ⊗[ℤ] B → K` fails to be surjective if and only if `A`
and `B` are both contained in a discrete valuation subring of `K`.

## Main results

* `Subring.not_surjective_tensorProduct_iff_exists_isDiscreteValuationRing`: the criterion.

## References

* [Stacks Project, Tag 09N0](https://stacks.math.columbia.edu/tag/09N0)
-/

@[expose] public section

/-- A valuation subring containing a nonzero nonunit is not a field. -/
private theorem ValuationSubring.not_isField_of_mem_nonunits {K : Type*} [Field K]
    (V : ValuationSubring K) {c : K} (hc : c ∈ V.nonunits) (hc0 : c ≠ 0) : ¬ IsField V :=
  fun hf ↦ (V.mem_nonunits_iff_or.mp hc).resolve_left hc0
    (Subring.inv_mem_of_isField (R := V.toSubring) hf (V.nonunits_subset hc) hc0)

namespace Subring

universe u

/-- A subring that is a field and contains a subring whose fraction field is `K` is all of `K`. -/
private theorem eq_top_of_le_of_isField {K : Type*} [Field K] {A C : Subring K}
    [IsFractionRing A K] (hAC : A ≤ C) (hC : IsField C) : C = ⊤ := by
  refine (Subring.eq_top_iff' C).2 fun k ↦ ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A k
  have hb0 : (b : K) ≠ 0 := fun hz ↦ nonZeroDivisors.ne_zero hb (Subtype.ext hz)
  rw [div_eq_mul_inv]
  exact C.mul_mem (hAC a.2) (inv_mem_of_isField hC (hAC b.2) hb0)

/-- If two subrings of a field lie in a common discrete valuation subring, the multiplication
map from their tensor product is not surjective. -/
private theorem not_surjective_tensorProduct_of_le_isDiscreteValuationRing {K : Type u} [Field K]
    {A B O : Subring K} [IsDiscreteValuationRing O] (hAO : A ≤ O) (hBO : B ≤ O) :
    ¬ Function.Surjective
      (Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
        B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _)) := by
  intro hsurj
  have hmap : ∀ z, Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
      B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _) z ∈ O := by
    intro z
    induction z with
    | tmul a b =>
      simpa [Algebra.TensorProduct.lift_tmul] using O.mul_mem (hAO a.2) (hBO b.2)
    | add x y hx hy =>
      simpa only [map_add] using O.add_mem hx hy
  have hOtop : O = ⊤ := (Subring.eq_top_iff' O).2 fun x ↦ by
    obtain ⟨z, rfl⟩ := hsurj x
    exact hmap z
  have hOfield : IsField O := by
    rw [hOtop]
    exact Subring.topEquiv.toMulEquiv.isField (Field.toIsField K)
  exact IsDiscreteValuationRing.not_isField O hOfield

/-- Let `A` and `B` be subrings of a field `K`, where `A` is Noetherian of dimension one and has
fraction field `K`. The multiplication map `A ⊗[ℤ] B → K` is not surjective if and only if `A` and
`B` are contained in a common discrete valuation subring of `K`. -/
@[stacks 09N0]
theorem not_surjective_tensorProduct_iff_exists_isDiscreteValuationRing
    {K : Type u} [Field K] (A B : Subring K)
    [IsFractionRing A K] [IsNoetherianRing A]
    (h_dim : ringKrullDim A = 1) :
    (¬ Function.Surjective
      (Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
        B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _))) ↔
      ∃ O : Subring K, IsDiscreteValuationRing O ∧ A ≤ O ∧ B ≤ O := by
  let f := Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
    B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _)
  let C : Subring K := f.toRingHom.range
  have hAC : A ≤ C := fun x hx ↦
    ⟨(⟨x, hx⟩ : A) ⊗ₜ[ℤ] (1 : B), by simp [f, Algebra.TensorProduct.lift_tmul]⟩
  have hBC : B ≤ C := fun y hy ↦
    ⟨(1 : A) ⊗ₜ[ℤ] (⟨y, hy⟩ : B), by simp [f, Algebra.TensorProduct.lift_tmul]⟩
  constructor
  · intro hns
    have hCfield : ¬ IsField C := fun hCf ↦ hns fun k ↦
      RingHom.mem_range.1 ((Subring.eq_top_iff' C).1 (eq_top_of_le_of_isField hAC hCf) k)
    obtain ⟨I, hbot, htop⟩ :=
      (Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top (R := C)).mp hCfield
    obtain ⟨V, hCV, hI_nonunits⟩ :=
      Ideal.image_subset_nonunits_valuationSubring I (ne_of_lt htop)
    obtain ⟨c, hcI, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hbot)
    have hAO : A ≤ V.toSubring := hAC.trans hCV
    have hNoeth : IsNoetherianRing (↥V.toSubring) := by
      refine krull_akizuki (↥A) K K h_dim V.toSubring ?_
      rintro _ ⟨a, rfl⟩
      exact hAO a.2
    have hDVR : IsDiscreteValuationRing V :=
      (isNoetherianRing_iff_isDiscreteValuationRing_or_isField V).mp hNoeth |>.resolve_right
        (V.not_isField_of_mem_nonunits (hI_nonunits ⟨c, hcI, rfl⟩) fun hz ↦ hc0 (Subtype.ext hz))
    exact ⟨V.toSubring, hDVR, hAO, hBC.trans hCV⟩
  · rintro ⟨O, hDVR, hAO, hBO⟩
    exact not_surjective_tensorProduct_of_le_isDiscreteValuationRing hAO hBO

end Subring
