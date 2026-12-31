/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.NatInt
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
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation

/-!
# Multiplication by an element of degree one on a Tate resolution

Let $V$ be a Tate resolution of an $R$-algebra $S$ (a strictly graded-commutative differential
graded $R$-algebra, free in each degree, resolving $S$) and $y \in V_1$ with $\partial y = f$.
Left multiplication $\sigma$ by $y$ satisfies $\sigma^2 = 0$ and
$\partial\sigma + \sigma\partial = f$.  If $f \in I \cdot \ker(R \to S)$ for an ideal $I$, such
a $y$ exists in $I V_1$, and then $\sigma(V) \subseteq I V$.

## Main definitions

* `DividedPowers.TateResolution.Resolution.mulLeftAt`: the map $\sigma$.

## Main results

* `DividedPowers.TateResolution.Resolution.mulLeftAt_comp_mulLeftAt`: $\sigma^2 = 0$.
* `DividedPowers.TateResolution.Resolution.differentialAt_mulLeftAt_succ`:
  $\partial\sigma + \sigma\partial = f$.
* `DividedPowers.TateResolution.Resolution.exists_mem_smul_grade_one_differential_eq`: existence
  of $y \in I V_1$ with $\partial y = f$.

## Implementation notes

The resolution is AxiomMath's `DividedPowers.TateResolution.Resolution` (Stacks 09PN).

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 3.3.5 (2).

## Tags

Tate resolution, differential graded algebra, homotopy
-/

@[expose] public section

universe u

namespace DividedPowers.TateResolution.Resolution

variable {R S σ : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {φ : MvPolynomial σ R →ₐ[R] S} (T : Resolution R S σ φ)

/-- The differential between homogeneous pieces is the restriction of the differential. -/
@[simp]
theorem coe_differentialAt (i : ℕ) (x : T.grade (i + 1)) :
    (T.differentialAt i x : T.A) = T.differential x := rfl

/-- Left multiplication by an element `y` of degree one, from the piece of degree `i` to the piece
of degree `i + 1`. -/
noncomputable def mulLeftAt (y : T.A) (hy : y ∈ T.grade 1) (i : ℕ) :
    T.grade i →ₗ[R] T.grade (i + 1) := by
  letI : Ring T.A := T.ring
  letI : Algebra R T.A := T.algebra
  letI : GradedAlgebra T.grade := T.graded
  exact ((LinearMap.mulLeft R y).comp (T.grade i).subtype).codRestrict (T.grade (i + 1))
    fun x ↦ add_comm 1 i ▸ SetLike.mul_mem_graded hy x.2

/-- The underlying element of `T.mulLeftAt y hy i x` is `y * x`. -/
theorem coe_mulLeftAt (y : T.A) (hy : y ∈ T.grade 1) (i : ℕ) (x : T.grade i) :
    letI : Ring T.A := T.ring
    (T.mulLeftAt y hy i x : T.A) = y * x := rfl

/-- Left multiplication by an element of degree one squares to zero: an element of odd degree
of a strictly graded-commutative algebra has square zero. -/
theorem mulLeftAt_comp_mulLeftAt (y : T.A) (hy : y ∈ T.grade 1) (i : ℕ) :
    T.mulLeftAt y hy (i + 1) ∘ₗ T.mulLeftAt y hy i = 0 := by
  let : Ring T.A := T.ring
  let : Algebra R T.A := T.algebra
  let : GradedAlgebra T.grade := T.graded
  let : IsStrictlyGradedComm T.grade := T.strict
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change y * (y * (x : T.A)) = 0
  rw [← mul_assoc, ← sq, IsStrictlyGradedComm.odd_sq_zero (𝒜 := T.grade) (d := 0) hy, zero_mul]

/-- If $\partial y = f$ for `y` of degree one, then $\partial(y x) = f x$ for `x` of degree
zero. -/
theorem differentialAt_mulLeftAt_zero (y : T.A) (hy : y ∈ T.grade 1) (f : R)
    (hf : letI : Ring T.A := T.ring; letI : Algebra R T.A := T.algebra
      T.differential y = algebraMap R T.A f) :
    T.differentialAt 0 ∘ₗ T.mulLeftAt y hy 0 = f • LinearMap.id := by
  let : Ring T.A := T.ring
  let : Algebra R T.A := T.algebra
  let : GradedAlgebra T.grade := T.graded
  let : IsStrictlyGradedComm T.grade := T.strict
  let : IsDifferentialGradedAlgebra T.grade T.differential := T.dga
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change T.differential (y * (x : T.A)) = f • (x : T.A)
  rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := T.grade) (d := T.differential) hy x.2, hf,
    IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := T.grade) (d := T.differential) x.2,
    mul_zero, smul_zero, add_zero, Algebra.smul_def]

/-- If $\partial y = f$ for `y` of degree one, then left multiplication by `y` is a homotopy
between multiplication by `f` and zero: $\partial(y x) + y\,\partial x = f x$ (the Leibniz
rule). -/
theorem differentialAt_mulLeftAt_succ (y : T.A) (hy : y ∈ T.grade 1) (f : R)
    (hf : letI : Ring T.A := T.ring; letI : Algebra R T.A := T.algebra
      T.differential y = algebraMap R T.A f) (i : ℕ) :
    T.differentialAt (i + 1) ∘ₗ T.mulLeftAt y hy (i + 1) +
        T.mulLeftAt y hy i ∘ₗ T.differentialAt i = f • LinearMap.id := by
  let : Ring T.A := T.ring
  let : Algebra R T.A := T.algebra
  let : GradedAlgebra T.grade := T.graded
  let : IsStrictlyGradedComm T.grade := T.strict
  let : IsDifferentialGradedAlgebra T.grade T.differential := T.dga
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change T.differential (y * (x : T.A)) + y * T.differential (x : T.A) = f • (x : T.A)
  rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := T.grade) (d := T.differential) hy x.2, hf,
    pow_one, neg_one_smul, neg_add_cancel_right, Algebra.smul_def]

/-- If `y` is a combination of elements of degree one with coefficients in an ideal `I`, then
left multiplication by `y` has image in `I` times the next piece. -/
theorem mulLeftAt_mem_smul_top (I : Ideal R) (y : T.A) (hy : y ∈ T.grade 1)
    (hyI : y ∈ I • T.grade 1) (i : ℕ) (x : T.grade i) :
    T.mulLeftAt y hy i x ∈ I • (⊤ : Submodule R (T.grade (i + 1))) := by
  let : Ring T.A := T.ring
  let : Algebra R T.A := T.algebra
  let : GradedAlgebra T.grade := T.graded
  have key : y * (x : T.A) ∈ I • T.grade (i + 1) := by
    refine Submodule.smul_induction_on hyI (fun a ha y' hy' ↦ ?_) fun y₁ y₂ h₁ h₂ ↦ ?_
    · rw [smul_mul_assoc]
      exact Submodule.smul_mem_smul ha (add_comm 1 i ▸ SetLike.mul_mem_graded hy' x.2)
    · rw [add_mul]
      exact add_mem h₁ h₂
  have hmap : I • T.grade (i + 1) =
      Submodule.map (T.grade (i + 1)).subtype (I • (⊤ : Submodule R (T.grade (i + 1)))) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  rw [hmap] at key
  obtain ⟨w, hw, hwx⟩ := key
  have : w = T.mulLeftAt y hy i x := Subtype.ext hwx
  exact this ▸ hw

/-- For an element `f` of `I * J`, where `J` is the kernel of `R → S`, there is `y` of degree one
with coefficients in `I` and boundary `f`. -/
theorem exists_mem_smul_grade_one_differential_eq (I : Ideal R) (f : R)
    (hf : f ∈ I * RingHom.ker (algebraMap R S)) :
    letI : Ring T.A := T.ring
    letI : Algebra R T.A := T.algebra
    ∃ y ∈ I • T.grade 1, T.differential y = algebraMap R T.A f := by
  let : Ring T.A := T.ring
  let : Algebra R T.A := T.algebra
  let : GradedAlgebra T.grade := T.graded
  refine Submodule.mul_induction_on hf (fun a ha s hs ↦ ?_)
    fun f₁ f₂ ⟨y₁, h₁, e₁⟩ ⟨y₂, h₂, e₂⟩ ↦ ?_
  · obtain ⟨y, hy, hys⟩ := T.exact_zero (algebraMap R T.A s) (SetLike.algebraMap_mem_graded _ s)
      (by rw [AlgHom.commutes]; exact hs)
    refine ⟨a • y, Submodule.smul_mem_smul ha hy, ?_⟩
    rw [map_smul, hys, Algebra.smul_def, ← map_mul]
  · exact ⟨y₁ + y₂, add_mem h₁ h₂, by rw [map_add, e₁, e₂, map_add]⟩

end DividedPowers.TateResolution.Resolution
