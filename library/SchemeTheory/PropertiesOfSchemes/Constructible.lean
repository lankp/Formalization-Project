/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/Constructible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Topology.Spectral.LimitGeneralizations
public import Preliminaries.Tags.StacksAttribute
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
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Locally constructible subsets of schemes

## Main results

* `AlgebraicGeometry.isLocallyConstructible_iff_forall_affineOpens`: a subset of a scheme is locally
  constructible if and only if its restriction to every affine open is constructible ([Stacks, Tag
  054C]).
* `AlgebraicGeometry.spectralSpace_affineOpen`: an affine open of a scheme is a spectral space.
* `AlgebraicGeometry.spectralSpace_of_compactSpace_of_quasiSeparatedSpace`: so is a quasi-compact
  and quasi-separated scheme ([Stacks, Tag 094L]).

## References

* [Stacks Project, Tag 054C](https://stacks.math.columbia.edu/tag/054C)
* [Stacks Project, Tag 094L](https://stacks.math.columbia.edu/tag/094L)
* [Stacks Project, Tag 0AAW](https://stacks.math.columbia.edu/tag/0AAW)
-/

@[expose] public section

open Topology TopologicalSpace
open scoped Set.Notation

universe u

namespace AlgebraicGeometry

/-- An affine open of a scheme is a spectral space. -/
theorem spectralSpace_affineOpen {X : Scheme.{u}} (U : X.affineOpens) :
    SpectralSpace (U.1 : Set X) :=
  let : IsAffine (U : Scheme) := U.property
  { toT0Space := (U : X.Opens).2.isOpenEmbedding_subtypeVal.isEmbedding.t0Space
    toCompactSpace := isCompact_iff_compactSpace.mp U.property.isCompact
    toQuasiSober := (U : X.Opens).2.isOpenEmbedding_subtypeVal.quasiSober
    toQuasiSeparatedSpace := AlgebraicGeometry.quasiSeparatedSpace_of_isAffine (U : Scheme)
    toPrespectralSpace := (U : X.Opens).2.isOpenEmbedding_subtypeVal.prespectralSpace }

/-- A subset of a scheme is locally constructible if and only if its restriction to every affine
open is constructible ([Stacks, Tag 054C], [SGA, 3 VIB 3.7]). -/
@[stacks 054C]
theorem isLocallyConstructible_iff_forall_affineOpens
    {X : Scheme.{u}} (E : Set X) :
    Topology.IsLocallyConstructible E ↔
      ∀ U : X.affineOpens, Topology.IsConstructible ((U.1 : Set X) ↓∩ E) := by
  rw [Topology.IsLocallyConstructible.iff_of_isOpenCover
    (U := fun U : X.affineOpens ↦ U) (by exact iSup_affineOpens_eq_top X)]
  refine ⟨fun h i ↦ ?_, fun h i ↦ (h i).isLocallyConstructible⟩
  have := Topology.IsOpenEmbedding.prespectralSpace i.1.2.isOpenEmbedding_subtypeVal
  have : QuasiSeparatedSpace (i.1 : Set X) := @quasiSeparatedSpace_of_isAffine _ i.property
  have := isCompact_iff_compactSpace.mp i.property.isCompact
  exact (h i).isConstructible

/-- A quasi-compact and quasi-separated scheme is a spectral space ([Stacks, Tag 094L], [SGA, 4 IV
4.2.1]). -/
@[stacks 094L]
instance spectralSpace_of_compactSpace_of_quasiSeparatedSpace (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] : SpectralSpace X where

end AlgebraicGeometry
