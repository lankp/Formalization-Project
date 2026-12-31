/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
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
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.ENatToNat
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Zero
public import Preliminaries.CommutativeAlgebra.LocalRing.MaximalIdeal.Basic
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Integral
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Profinite
public import Preliminaries.Tags.StacksAttribute

/-!
# Integral closure of the ground field in global sections

The global sections of a connected reduced scheme over a field that are integral over that field
form a field.

## Main results

* `AlgebraicGeometry.integralClosure_globalSections_isField`: the integral closure of the ground
  field in the global sections of a connected reduced scheme is a field.

## References

* [Stacks Project, Tag 04MI](https://stacks.math.columbia.edu/tag/04MI)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- An integral algebra over a field has Krull dimension at most zero. -/
private lemma krullDimLE_zero_of_isIntegral (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.IsIntegral k A] : Ring.KrullDimLE 0 A :=
  .mk₀ fun q _ ↦ Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := k) q inferInstance

/-- The spectrum of a ring of Krull dimension at most zero is totally disconnected. -/
private lemma totallyDisconnectedSpace_primeSpectrum (A : Type*) [CommRing A]
    [Ring.KrullDimLE 0 A] : TotallyDisconnectedSpace (PrimeSpectrum A) := by
  have h : ∀ p q : Ideal A, p.IsPrime → q.IsPrime → p ≤ q → p = q :=
    fun p q hp hq hpq ↦ hp.isMaximal'.eq_of_le hq.ne_top hpq
  exact ((spec_profinite_tfae A).out 5 3).mp h

/-- Let `g : X ⟶ Spec A` be the morphism given by a ring homomorphism `φ` from `A` to the global
sections of `X`. The section `φ a` is a unit at `x` if and only if `a` is not in the prime
`g x`. -/
private lemma mem_basicOpen_iff_notMem_homEquiv {X : Scheme.{u}} {A : CommRingCat.{u}}
    (φ : A ⟶ Γ(X, ⊤)) (a : A) (x : X) :
    x ∈ X.basicOpen (φ a) ↔
      a ∉ (ΓSpec.adjunction.homEquiv X (Opposite.op A) φ.op x).asIdeal := by
  let g : X ⟶ Spec A := ΓSpec.adjunction.homEquiv X (Opposite.op A) φ.op
  have happ : g.appTop ((Scheme.ΓSpecIso A).inv a) = φ a :=
    ConcreteCategory.congr_hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ) a
  rw [← happ, ← g.preimage_basicOpen_top]
  change g x ∈ (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv a) ↔ _
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen a _

/-- The integral closure of the ground field in the global sections of a connected reduced scheme
over that field is a field. -/
@[stacks 04MI]
lemma integralClosure_globalSections_isField
    (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [ConnectedSpace X] [IsReduced X] :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    IsField (integralClosure k Γ(X, ⊤)) := by
  let _ : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  let A := integralClosure k Γ(X, ⊤)
  let φ : CommRingCat.of A ⟶ Γ(X, ⊤) := CommRingCat.ofHom A.val.toRingHom
  let g : X ⟶ Spec (.of A) := ΓSpec.adjunction.homEquiv X (Opposite.op (.of A)) φ.op
  have : Ring.KrullDimLE 0 A := krullDimLE_zero_of_isIntegral k A
  have : TotallyDisconnectedSpace (Spec (.of A)) := totallyDisconnectedSpace_primeSpectrum A
  let x₀ : X := Classical.arbitrary X
  have hconst (x : X) : g x = g x₀ :=
    TotallyDisconnectedSpace.eq_of_continuous g g.continuous x x₀
  have : IsLocalRing A := by
    refine (isLocalRing_iff_exists_maximal_isUnit (R := A)).2
      ⟨(g x₀).asIdeal, (g x₀).isPrime.isMaximal', fun a ha ↦ ?_⟩
    have hunit : IsUnit (φ a) := X.toRingedSpace.isUnit_of_isUnit_germ ⊤ (φ a) fun x hx ↦
      (X.mem_basicOpen (φ a) x hx).mp
        ((mem_basicOpen_iff_notMem_homEquiv φ a x).mpr (hconst x ▸ ha))
    exact IsArtinianRing.isUnit_of_nonZeroDivisor_of_isIntegral' (R := k)
      (mem_nonZeroDivisors_of_injective Subtype.val_injective hunit.mem_nonZeroDivisors)
  have : _root_.IsReduced A := isReduced_of_injective A.val.toRingHom Subtype.val_injective
  exact Ring.KrullDimLE.isField_of_isReduced (R := A)

end AlgebraicGeometry

end
