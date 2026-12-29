/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierPullbackCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Localization.BaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.Source
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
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
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.ZariskisMainTheorem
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
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleStalkPointDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced

/-!
# Criteria for the pullback of an effective Cartier divisor on an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` and let `D ⊆ Y` be an
effective Cartier divisor.  The pullback of `D` along `f` is defined — its inverse image
`f⁻¹(D) ⊆ X` is again an effective Cartier divisor — in each of two cases: when `f` carries no
weakly associated point of `X` into `|D|`, and when `f` is flat.  Both are reduced, through the
étale-chart characterization of Stacks 083C, to the corresponding criteria for schemes.

## Main results

* `AlgebraicGeometry.Space.isPullbackDefined_of_isFlat`: **Stacks 083Z (2)**, the pullback is
  defined along a flat morphism.

## Implementation notes

The chart comparison for weakly associated points goes through Stacks 04KF: the étale local ring
of the space at a geometric point is the strict henselization of the local ring of a scheme chart
at the induced point, and a strict henselization is flat over the ring it henselizes with maximal
ideal generated by the maximal ideal below, so weak association of the maximal ideal passes from
the chart to the space.  Only that direction is needed, and it uses no base-change formula for
the geometric stalk.

## References

* [Stacks Project, Tag 083Z](https://stacks.math.columbia.edu/tag/083Z)
* [Stacks Project, Tag 083C](https://stacks.math.columbia.edu/tag/083C)
* [Stacks Project, Tag 02OO](https://stacks.math.columbia.edu/tag/02OO)
* [Stacks Project, Tag 056M](https://stacks.math.columbia.edu/tag/056M)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 0CTX](https://stacks.math.columbia.edu/tag/0CTX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 083Z (2).** The pullback of an effective Cartier divisor `D ⊆ Y` along a flat
morphism `f : X ⟶ Y` of algebraic spaces is defined.

A surjective étale scheme chart `q : V ⟶ Y` lifts to a surjective étale scheme chart
`p : U ⟶ X` sitting over it by a morphism `α : U ⟶ V` of the site, and `α` is flat because `f`
is.  By Stacks 083C the inverse image of `D` is an effective Cartier divisor on `V`, hence by
the scheme case Stacks 02OO also on `U`; and the inverse image of `D` on `U` through `α` is the
inverse image of `f⁻¹(D)` through `p`, so Stacks 083C applies again, on `X`. -/
@[stacks 083Z "part (2): a flat morphism"]
theorem isPullbackDefined_of_isFlat {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (D : ClosedSubspaces B S hS Y.1) (hD : IsEffectiveCartierDivisor B S hS Y D)
    (hf : IsFlat B S hS f.hom) :
    IsPullbackDefined B S hS f D := by
  obtain ⟨V, q, hqSurj, hqEtale⟩ := Y.2.exists_atlas
  obtain ⟨U, p, α, hcomm, hpSurj, hpEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS X.2 Y.2 f.hom V q hqSurj hqEtale
  have : Flat ((BigFppfOver.toScheme B S hS).map α) :=
    hf U V p q α hpEtale hqEtale hcomm.symm
  obtain ⟨I, R, j, e, hI, hmap, hran⟩ :=
    isSchemeEffectiveCartierPullback_comp_of_flat B S hS Y D q α
      (hasEffectiveCartierEtalePullbacks_of_isEffectiveCartier B S hS Y D hD V q
        (isEtale_of_presheaf_etale B S hS hqEtale))
  refine isEffectiveCartierDivisor_of_hasEffectiveCartierEtaleCover B S hS X _
    ⟨U, p, isEtale_of_presheaf_etale B S hS hpEtale,
      (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U p).1 hpSurj,
      I, R, j, e, hI, hmap, ?_⟩
  rw [← hran]
  change (D.1.preimage f.hom).preimage p = _
  rw [← Subfunctor.preimage_comp, hcomm]

end AlgebraicGeometry.Space

end
