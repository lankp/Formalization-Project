/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DegreeZeroLocalizationArbitraryDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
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
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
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
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction

/-!
# Fractions in the degree-zero localization of a graded module

## Main results

* `DCAG.SheafOfModules.mk_mem_degreeZeroLocalization_of_degree`: for `f` of degree `d` and `x` of
  degree `n * d`, the fraction `x / fⁿ` lies in the degree-zero part of `M_f`.

## References

* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

open DirectSum

universe u v w t

/-- The natural numbers act on `ℤ` by translation. -/
local instance instVAddNatIntDegreeZeroArbitraryDegree : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

variable {R : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing R] [AddCommGroup M] [Module R M]
  [SetLike σ R] [AddSubgroupClass σ R] (A : ℕ → σ) [GradedRing A]
  [SetLike τ M] [AddSubgroupClass τ M] (B : ℤ → τ) [Decomposition B]
  [SetLike.GradedSMul A B] {f : R} {d : ℕ}

/-- For `f` of degree `d` and `x` of degree `n * d`, the fraction `x / fⁿ` lies in the degree-zero
part of `M_f`. -/
theorem mk_mem_degreeZeroLocalization_of_degree (hf : f ∈ A d) (n : ℕ) (x : M)
    (hx : x ∈ B ((n * d : ℕ) : ℤ)) :
    LocalizedModule.mk (S := Submonoid.powers f) x ⟨f ^ n, by exact ⟨n, rfl⟩⟩ ∈
      GradedModuleDegreeZeroLocalization A B f := by
  let := Module.compHom (R := Localization.Away f)
    (LocalizedModule.Away (R := R) f M)
    (algebraMap (HomogeneousLocalization.Away A f) (Localization.Away f))
  refine Submodule.subset_span ⟨d, n, hf, x, ?_, rfl⟩
  rwa [nsmul_eq_mul, ← Nat.cast_mul]

end DCAG.SheafOfModules
