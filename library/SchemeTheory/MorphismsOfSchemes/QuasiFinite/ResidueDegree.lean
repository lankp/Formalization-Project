/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/ResidueDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Preliminaries.CommutativeAlgebra.Artinian.Basic

/-!
# Residue degrees of a finite-dimensional algebra

* `Algebra.sum_finrank_residueField_le_finrank`: the sum of the residue degrees at distinct maximal
  ideals of a finite-dimensional algebra over a field is at most the dimension of the algebra. -/

@[expose] public section

namespace Algebra

/-- The sum of the residue degrees at finitely many distinct maximal ideals of a finite-dimensional
commutative algebra over a field is at most the dimension of the algebra. -/
public lemma sum_finrank_residueField_le_finrank
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]
    {t : ℕ} (𝔪 : Fin t → MaximalSpectrum A) (h𝔪 : Function.Injective 𝔪) :
    ∑ i, Module.finrank k (𝔪 i).asIdeal.ResidueField ≤ Module.finrank k A := by
  have hpair : Pairwise fun i j => IsCoprime (𝔪 i).asIdeal (𝔪 j).asIdeal :=
    fun i j hij => Ideal.isCoprime_of_isMaximal fun he => hij (h𝔪 (MaximalSpectrum.ext he))
  let f : (i : Fin t) → A →ₗ[k] (𝔪 i).asIdeal.ResidueField :=
    fun i => (Algebra.linearMap A _).restrictScalars k
  have hsurjf : Function.Surjective (LinearMap.pi f) := by
    intro x
    choose y hy using fun i => (𝔪 i).asIdeal.algebraMap_residueField_surjective (x i)
    obtain ⟨a, ha⟩ := Ideal.pi_mkQ_surjective hpair fun i => (𝔪 i).asIdeal.mkQ (y i)
    refine ⟨a, funext fun i => ?_⟩
    change algebraMap A (𝔪 i).asIdeal.ResidueField a = x i
    rw [← hy i, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
    exact (Submodule.Quotient.eq _).mp (congr_fun ha i)
  have (i : Fin t) : Module.Finite k (𝔪 i).asIdeal.ResidueField :=
    .of_surjective (f i) (𝔪 i).asIdeal.algebraMap_residueField_surjective
  calc
    ∑ i, Module.finrank k (𝔪 i).asIdeal.ResidueField =
        Module.finrank k (∀ i, (𝔪 i).asIdeal.ResidueField) := (Module.finrank_pi_fintype k).symm
    _ ≤ Module.finrank k A := LinearMap.finrank_le_finrank_of_surjective hsurjf

end Algebra
