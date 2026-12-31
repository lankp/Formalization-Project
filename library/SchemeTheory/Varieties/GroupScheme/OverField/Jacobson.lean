/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/Jacobson.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Algebra.Lie.OfAssociative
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
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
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
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.Topology.JacobsonSpace
public import Preliminaries.CommutativeAlgebra.Jacobson.Nullstellensatz
public import Preliminaries.SetTheory.Basic

/-!
# Large field extensions make a scheme Jacobson

Let `X` be a scheme over a field `k` and let `K/k` be an extension of fields whose cardinality
exceeds the size of `X`.  Then the base change `X_K` is a Jacobson space.

## Main results

* `AlgebraicGeometry.jacobsonSpace_pullback_of_size_lt`
* `AlgebraicGeometry.jacobsonSpace_pullback_of_large_cardinality`

## References

* [Stacks Project, Tag 0479](https://stacks.math.columbia.edu/tag/0479)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry CommRingCat

namespace AlgebraicGeometry

universe u

/-- Let `K/k` be an extension of fields and let `R` be a ring with a morphism `Spec R ⟶ Spec k`.  If
`R` has smaller cardinality than `K`, then `Spec R ×_{Spec k} Spec K` is a Jacobson space. -/
private theorem jacobsonSpace_pullback_Spec_of_card_lt
    (k : Type u) [Field k] (R : CommRingCat.{u}) (f : Spec R ⟶ Spec (.of k))
    (K : Type u) [Field K] [Algebra k K] (hK : Cardinal.mk R < Cardinal.mk K) :
    JacobsonSpace ↑(pullback f (Spec.map (ofHom (algebraMap k K)))) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  let _ : Algebra k R := φ.hom.toAlgebra
  have := isJacobsonRing_tensorProduct_of_card_lt k R K (Cardinal.lift_lt.mpr hK)
  have : JacobsonSpace (Spec (.of (TensorProduct k K R))) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp this
  let e := pullbackSymmetry (Spec.map φ) (Spec.map (ofHom (algebraMap k K))) ≪≫
    pullbackSpecIso k K R
  exact .of_isClosedEmbedding e.hom.homeomorph.isClosedEmbedding

/-- Let `X` be a scheme over a field `k` and let `K/k` be an extension of fields whose cardinality
exceeds the size of `X`.  Then `X_K` is a Jacobson space. -/
theorem jacobsonSpace_pullback_of_size_lt
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    (K : Type u) [Field K] [Algebra k K] (hK : X.size < Cardinal.mk K) :
    JacobsonSpace ↑(pullback f (Spec.map (ofHom (algebraMap k K)))) := by
  let 𝒱 := Scheme.Pullback.openCoverOfLeft X.affineCover f (Spec.map (ofHom (algebraMap k K)))
  rw [𝒱.isOpenCover_opensRange.jacobsonSpace_iff]
  intro i
  let i' : X.affineCover.I₀ := i
  let j := X.affineOpenCover.f i'
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (X.affineCover.f i'))
  have hcard : Cardinal.mk (X.affineOpenCover.X i') ≤ X.size :=
    (Cardinal.mk_congr (j.appIso ⊤ ≪≫
      Scheme.ΓSpecIso (X.affineOpenCover.X i')).commRingCatIsoToRingEquiv.toEquiv).ge.trans
      (X.mk_sections_le_size ⟨j ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion j⟩)
  have : JacobsonSpace (𝒱.X i) :=
    jacobsonSpace_pullback_Spec_of_card_lt k _ (j ≫ f) K (hcard.trans_lt hK)
  exact .of_isClosedEmbedding
    (𝒱.f i).isOpenEmbedding.isEmbedding.toHomeomorph.symm.isClosedEmbedding

/-- For every scheme `X` over a field `k`, the base change of `X` to every extension of `k` of
sufficiently large cardinality is a Jacobson space. -/
@[stacks 0479 "base_change_jacobson"]
theorem jacobsonSpace_pullback_of_large_cardinality
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    ∃ κ : Cardinal.{u}, ∀ (K : Type u) [Field K] [Algebra k K],
      κ ≤ Cardinal.mk K →
        JacobsonSpace ↑(pullback f (Spec.map (ofHom (algebraMap k K)))) :=
  ⟨Order.succ X.size, fun K _ _ hK ↦
    jacobsonSpace_pullback_of_size_lt k X f K ((Order.lt_succ X.size).trans_le hK)⟩

end AlgebraicGeometry

end
