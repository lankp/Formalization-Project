/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohenMacaulayLocus
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Defs
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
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
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import Preliminaries.Tags.Attribute
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Varieties.FiberRank.GenericPoint
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Pushforward
import SchemeTheory.Divisors.GenericFunctions.CodimensionOne
import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic

/-!
# The rational section on a modification: existence

Let $h \colon Y \to W$ be a proper birational morphism of normal Noetherian schemes and $\omega$ a
dualizing complex of `W`.  Then $h^!\omega$ is a dualizing complex of `Y`
(`DCAG.Duality.isDualizingComplex_properShriek`), and a rational section `s` of $\omega$
corresponds to exactly one rational section of $h^!\omega$ under the trace.

## Main results

* `AlgebraicGeometry.existsUnique_rationalSection_properShriek`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

public section

open CategoryTheory Order
open DCAG.Duality DCAG.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNoetherian Y] {G : quasiCoherentDerivedCategory Y}
  {ω : quasiCoherentDerivedCategory W}

variable [IsNormal W] [IsReduced Y]

/-- The relation $\tau(s') = s$ determines `s'`, for every morphism $t \colon \mathbf{R}h_*G \to
\omega$ which is an isomorphism on the stalks over $U_h$. -/
theorem existsUnique_isTraceLift (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (t : (pushforwardQCoh h).obj G ⟶ ω)
    (ht : ∀ w ∈ h.isoOpen, ∀ m, IsIso ((modulesStalkFunctor W w).map
      ((DerivedCategory.homologyFunctor W.Modules m).map t.hom)))
    (s : RationalSection ω.obj) :
    ∃! s' : RationalSection G.obj, ∀ ζ : genericPoints Y,
      ∃ e : s'.degree ζ = s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩,
        IsTraceLift h t ζ.1 _ (e ▸ s'.val ζ) (s.val ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩) := by
  have hU (ζ : genericPoints Y) : h ζ.1 ∈ h.isoOpen := mem_isoOpen_of_coheight_le_one h hh
    (coheight_le_one_of_mem_genericPoints (hh.bijOn.mapsTo ζ.2))
  choose a ha using fun ζ : genericPoints Y ↦ exists_isTraceLift_iff h t (hU ζ)
    (s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩) (ht _ (hU ζ) _)
  refine ⟨⟨fun ζ ↦ s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩,
    fun ζ ↦ (a ζ).hom (s.val ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩), fun ζ h0 ↦ s.ne_zero _
      ((a ζ).toLinearEquiv.map_eq_zero_iff.1 h0)⟩, fun ζ ↦ ⟨rfl, (ha ζ _ _).2 rfl⟩, ?_⟩
  rintro ⟨d, v, hv⟩ hs
  obtain rfl : d = fun ζ ↦ s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩ := funext fun ζ ↦ (hs ζ).1
  obtain rfl : v = fun ζ ↦ (a ζ).hom (s.val ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩) :=
    funext fun ζ ↦ ((ha ζ _ _).1 (hs ζ).2).symm
  rfl

/-- **Definition 9.9 (1)** (`def:pairs`), the rational section $s_Y = \tau^{-1}(s)$ exists and is
unique: at a generic point $\zeta$ of `Y` it has the degree of `s` at $h(\zeta)$ and is mapped to
`s` by $\tau$. -/
theorem existsUnique_rationalSection_properShriek (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    ∃! s' : RationalSection ((properShriek h).obj ω).obj, ∀ ζ : genericPoints Y,
      ∃ e : s'.degree ζ = s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩,
        IsTraceLift h ((qcqsTrace h).app ω) ζ.1 _ (e ▸ s'.val ζ)
          (s.val ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩) :=
  existsUnique_isTraceLift h hh _
    (fun _ hw m ↦ isIso_stalk_qcqsTrace h ω (isBoundedBelow_of_isDualizingComplex _ hω) hw m) s

end AlgebraicGeometry
