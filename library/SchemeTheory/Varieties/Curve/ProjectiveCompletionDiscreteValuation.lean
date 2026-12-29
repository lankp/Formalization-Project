/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/ProjectiveCompletionDiscreteValuation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Basic
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.Extension
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.RingTheory.Localization.Integral
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Localization.FractionRing
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.CommRingCat
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import SchemeTheory.Divisors.GenericPointGluing.GenericPoints
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.DimensionTheorem
public import Mathlib.Algebra.Module.LocalizedModule.Exact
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
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Preliminaries.CommutativeAlgebra.Localization.FractionRing
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.NormalizationQuotient.Defs
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.Varieties.Curve.ProjectiveCompletion
public import SchemeTheory.Varieties.Defs.Dimension.Specialization
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Topology.Irreducible
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import SchemeTheory.Varieties.Curve.Normalization
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Stacks Tag 0BXW: the projective completion of a reduced curve has discrete valuation boundary

[Stacks, Tag 0BXW] says that a *reduced* separated scheme `X` of finite type over a field `k`
with `dim(X) ≤ 1` admits an open immersion `j : X ⟶ X'` with

1. `X'` H-projective over `k`, i.e. a closed subscheme of `ℙᵈ_k` for some `d`;
2. `j(X) ⊆ X'` dense and scheme-theoretically dense;
3. `X' \ X = {x₁, …, xₙ}` a finite set of closed points of `X'`;
4. the local rings `𝒪_{X', xᵢ}` discrete valuation rings.

The source's proof takes the completion `X ⟶ X̄` of [Stacks, Tag 0BXV] and replaces `X̄` by the
normalization `X'` of `X̄` in `X`. That normalization is finite over `X̄` by [Stacks, Tag 0BXS],
hence projective by [Stacks, Tag 0B3I], hence H-projective by [Stacks, Tag 087S], hence
H-projective over `k` by [Stacks, Tag 01WE]; the points of `X'` above the boundary of `X̄` have
one-dimensional local rings, so those local rings are discrete valuation rings by
[Stacks, Tag 0BXB].

## Main results

* `DCAG.CurveProjectiveCompletion.ringKrullDim_stalk_eq_one_of_notMem_genericPoints`: on a
  scheme of dimension at most one locally of finite type over a field, the local ring at a point
  which is not a generic point of an irreducible component has Krull dimension exactly one. This
  is the step "`dim(𝒪_{X', x'ᵢ}) = 1`" of the source's proof.

## Implementation notes

The first step of the proof is [Stacks, Tag 0A25]. Since `X` is reduced, the ample invertible
sheaf it needs is supplied by the reduced case [Stacks, Tag 09NX],
`DCAG.AmpleReducedDimensionOne.exists_isAmple_of_isReduced_of_topologicalKrullDim_le_one`,
rather than by [Stacks, Tag 09NZ].

**Clause (1) does not use [Stacks, Tag 0B3I] or [Stacks, Tag 087S]**, because the base `Spec k`
is affine. Let `i : X̄ ⟶ ℙⁿ_k` be the closed immersion of [Stacks, Tag 0BXV] and `ν : X' ⟶ X̄`
the normalization. Then:

* `ν ≫ i` is an affine morphism — `ν` is finite and `i` is a closed immersion — so the pullback
  along it of the hyperplane sheaf `𝒪(1)` of `ℙⁿ_k`, which is ample because `Spec k` is affine
  (`DCAG.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf`), is an ample invertible module
  on `X'` by [Stacks, Tag 0B3E] for an affine morphism
  (`DCAG.AmplePullback.isAmple_modulePullback_of_isAffineHom`).
* `X' ⟶ Spec k` is of finite type, so [Stacks, Tag 01VS] in the form
  `AlgebraicGeometry.isHQuasiProjective_of_exists_isAmple` makes it H-quasi-projective.
* `X' ⟶ Spec k` is proper, being a finite morphism followed by an H-projective one.
* Clause (2) of [Stacks, Tag 0BCL],
  `AlgebraicGeometry.isProjectiveMorphism_iff_isHQuasiProjective_and_isProper`, turns
  H-quasi-projective plus proper into H-projective.

This replaces the chain Tag 0B3I → Tag 087S(1) → Tag 01WE by Tag 0B3E → Tag 01VS → Tag 0BCL(2).
It is the same mathematics read in the opposite order: rather than make the finite morphism `ν`
projective over `X̄` and compose, it makes `X'` directly a closed subscheme of a projective space
over `k`.

**The dimension bound on `X'`** comes from the open immersion `X ⟶ X'`, not from a comparison
along `ν`. Both `X` and `X'` are locally of finite type over `k` and `X` is dense in `X'`, so
`DCAG.CurveProjectiveCompletion.topologicalKrullDim_le_of_dense_isOpenImmersion` gives
`dim(X') ≤ dim(X) ≤ 1` with no reference to `X̄`.

**Scheme-theoretic density** uses that `X'` is reduced — the normalization of a reduced scheme is
reduced — so the dense open `X` is scheme-theoretically dense: a dominant morphism out of a
reduced scheme is scheme-theoretically dominant.

**Clause (4) is spelled with the domain structure bundled**, as
`∃ _ : IsDomain (𝒪_{X',y}), IsDiscreteValuationRing (𝒪_{X',y})`, because
`IsDiscreteValuationRing` cannot be stated without an `IsDomain` instance.

## References

* [Stacks Project, Tag 0BXW](https://stacks.math.columbia.edu/tag/0BXW)
* [Stacks Project, Tag 0BXV](https://stacks.math.columbia.edu/tag/0BXV)
* [Stacks Project, Tag 0A25](https://stacks.math.columbia.edu/tag/0A25)
* [Stacks Project, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX)
* [Stacks Project, Tag 0BXS](https://stacks.math.columbia.edu/tag/0BXS)
* [Stacks Project, Tag 0BXB](https://stacks.math.columbia.edu/tag/0BXB)
* [Stacks Project, Tag 0BCL](https://stacks.math.columbia.edu/tag/0BCL)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.CurveProjectiveCompletion

/-! ### The local ring at a point which is not generic -/

/-- **On a scheme of dimension at most one locally of finite type over a field, the local ring at
a point outside a set containing all the generic points has Krull dimension one.**

Some generic point `η` specializes to the given point `z`, and `η ≠ z` because `z` is outside the
set; a nontrivial specialization strictly raises the Krull dimension of the local ring
([Stacks, Tag 0A21]), so that dimension is positive, and it is at most the dimension of the whole
scheme. -/
theorem ringKrullDim_stalk_eq_one_of_notMem_genericPoints (k : Type u) [Field k]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (hdim : topologicalKrullDim (Z : Type u) ≤ 1) {U : Set Z}
    (hgeneric : genericPoints Z ⊆ U) {z : Z} (hz : z ∉ U) :
    ringKrullDim (Z.presheaf.stalk z) = 1 := by
  obtain ⟨η, hηz, hηU⟩ := exists_specializes_mem_of_genericPoints_subset hgeneric z
  have hne : η ≠ z := fun h => hz (h ▸ hηU)
  have hlt := krullDimOfRing_stalk_lt_of_specialization k Z g hηz hne
  have hle : ringKrullDim (Z.presheaf.stalk z) ≤ 1 :=
    (DCAG.AlgebraicGeometry.NormalizationQuotient.ringKrullDim_stalk_le_topologicalKrullDim
      Z z).trans hdim
  have hpos : 0 < ringKrullDim (Z.presheaf.stalk z) :=
    lt_of_le_of_lt (ringKrullDim_nonneg_of_nontrivial) hlt
  cases hd : ringKrullDim (Z.presheaf.stalk z) with
  | bot => simp [hd] at hpos
  | coe d =>
    cases d with
    | top =>
      have hfalse : (1 : WithBot ℕ∞) = ⊤ := by simpa [hd] using hle
      exact absurd (WithBot.coe_injective hfalse) (WithTop.coe_ne_top (a := (1 : ℕ)))
    | coe m =>
      have hm : m = 1 := by
        norm_num [hd] at hpos hle
        omega
      simp [hm]

end DCAG.CurveProjectiveCompletion

end
