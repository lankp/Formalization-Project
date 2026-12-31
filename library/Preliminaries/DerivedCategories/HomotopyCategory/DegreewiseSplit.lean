/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/DegreewiseSplit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus

import Preliminaries.Tags.StacksAttribute

/-!
# Twists of cochain complexes

A morphism `φ : C ⟶ A⟦1⟧` of cochain complexes defines a differential on the graded object with
terms `A ⁿ ⊞ C ⁿ`. The result is the middle term of a termwise split exact sequence
`0 → A → twist φ → C → 0` with connecting morphism `φ`.

## Main definitions

* `CochainComplex.twist`: the twist of `A` by `C` along `φ`.
* `CochainComplex.twistHom`: the morphism `C ⟶ A⟦1⟧` given by a family of morphisms
  `C ^ q ⟶ A ^ (q + 1)`.

## Main results

* `CochainComplex.isStrictlyLE_mappingCone`: a bound above for a mapping cone.

## References

* [Stacks Project, Tag 014O](https://stacks.math.columbia.edu/tag/014O)
-/

@[expose] public section

add_to_stacks 014O "the rotated cone triangle is the triangle of a termwise split sequence"
  CochainComplex.mappingCone.triangleRotateIsoTriangleOfDegreewiseSplit
add_to_stacks 014O "the degreewise splitting of that sequence"
  CochainComplex.mappingCone.triangleRotateShortComplexSplitting

namespace CochainComplex

open CategoryTheory Limits

/-- The mapping cone of `f : K ⟶ L` is concentrated in degrees at most `n` if `K` is in degrees at
most `n + 1` and `L` in degrees at most `n`. -/
lemma isStrictlyLE_mappingCone {A : Type*} [Category A] [Preadditive A] {K L : CochainComplex A ℤ}
    (f : K ⟶ L) [HomologicalComplex.HasHomotopyCofiber f] (n₁ n₂ n : ℤ) [K.IsStrictlyLE n₁]
    [L.IsStrictlyLE n₂] (hn₁ : n₁ ≤ n + 1 := by lia) (hn₂ : n₂ ≤ n := by lia) :
    (mappingCone f).IsStrictlyLE n := by
  rw [isStrictlyLE_iff]
  intro i hi
  simp only [mappingCone.isZero_X_iff]
  exact ⟨K.isZero_of_isStrictlyLE n₁ _ (by lia), L.isZero_of_isStrictlyLE n₂ _ (by lia)⟩

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] {A C : CochainComplex 𝒜 ℤ}

section TwistHom

variable (u : ∀ q : ℤ, C.X q ⟶ A.X (q + 1))
  (hu : ∀ q : ℤ, u q ≫ A.d (q + 1) (q + 1 + 1) + C.d q (q + 1) ≫ u (q + 1) = 0)

/-- The morphism of complexes `C ⟶ A⟦1⟧` given by a family `u q : C ^ q ⟶ A ^ (q + 1)` with
`u q ≫ d + d ≫ u (q + 1) = 0`. -/
def twistHom : C ⟶ A⟦(1 : ℤ)⟧ where
  f q := u q
  comm' q q' hqq' := by
    obtain rfl : q' = q + 1 := hqq'.symm
    rw [shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_neg,
      neg_eq_iff_add_eq_zero]
    exact hu q

/-- In degree `q` the morphism `twistHom u hu` is `u q`. -/
lemma twistHom_f (q : ℤ) : (twistHom u hu).f q = u q := rfl

end TwistHom

variable [HasBinaryBiproducts 𝒜] (φ : C ⟶ A⟦(1 : ℤ)⟧)

/-- The twist of `A` by `C` along `φ : C ⟶ A⟦1⟧`: the complex with terms `A ⁿ ⊞ C ⁿ` and
differential `(a, x) ↦ (d a + φ x, d x)`. An abbreviation, so that the lemmas on
`CochainComplex.of` apply. -/
noncomputable abbrev twist : CochainComplex 𝒜 ℤ :=
  CochainComplex.of (fun n ↦ A.X n ⊞ C.X n)
    (fun n ↦ biprod.lift (biprod.fst ≫ A.d n (n + 1) + biprod.snd ≫ φ.f n)
      (biprod.snd ≫ C.d n (n + 1))) (fun n ↦ by
        have h : φ.f n ≫ (A⟦(1 : ℤ)⟧).d n (n + 1) = C.d n (n + 1) ≫ φ.f (n + 1) := φ.comm _ _
        rw [shiftFunctor_obj_d'] at h
        simp only [Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_neg] at h
        ext <;> simp [← h])

/-- The inclusion of `A` in its twist by `C`; an abbreviation as `twist`. -/
noncomputable abbrev twistι : A ⟶ twist φ where
  f _ := biprod.inl
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    ext <;> simp

/-- The projection of the twist of `A` by `C` onto `C`; an abbreviation as `twist`. -/
noncomputable abbrev twistπ : twist φ ⟶ C where
  f _ := biprod.snd
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    simp

/-- The composite of the inclusion of `A` and the projection onto `C` is zero. -/
lemma twistι_comp_twistπ : twistι φ ≫ twistπ φ = 0 := by
  ext n
  simp

/-- The term of degree `n` of the twist is `A ⁿ ⊞ C ⁿ`. -/
lemma twist_X (n : ℤ) : (twist φ).X n = (A.X n ⊞ C.X n) := rfl

/-- The differential of the twist is `(a, x) ↦ (d a + φ x, d x)`. -/
lemma twist_d (n : ℤ) : (twist φ).d n (n + 1) =
    biprod.lift (biprod.fst ≫ A.d n (n + 1) + biprod.snd ≫ φ.f n) (biprod.snd ≫ C.d n (n + 1)) := by
  apply of_d

/-- In degree `n` the inclusion of `A` in the twist is `biprod.inl`. -/
lemma twistι_f (n : ℤ) : (twistι φ).f n = biprod.inl := rfl

/-- In degree `n` the projection of the twist onto `C` is `biprod.snd`. -/
lemma twistπ_f (n : ℤ) : (twistπ φ).f n = biprod.snd := rfl

end CochainComplex

end
