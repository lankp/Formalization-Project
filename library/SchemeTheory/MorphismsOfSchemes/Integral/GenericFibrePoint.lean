/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Integral/GenericFibrePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.FibreCycles.SectionRange
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import Preliminaries.CommutativeAlgebra.Length.RingEquiv
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.MorphismsOfSchemes.Integral.Fiber

/-!
# Generic points of fibres over an integral base change

Let `g : X ⟶ T` be a morphism and let `i : T ⟶ S` be integral.  **A point of `X` which is a
generic point of an irreducible component of its own fibre of `g` is a generic point of an
irreducible component of its own fibre of `g ≫ i`.**  The fibre of `g ≫ i` through such a point
is the union of the fibres of `g` over the points of the fibre of `i` below it, and that fibre
of `i` carries no nontrivial specializations, every point of the source of an integral morphism
being closed in its own fibre.

This is the comparison the reduced fibre theorem needs between its two bases.  Its conclusion
speaks of the fibres of `Y ⟶ Spec B`, while the transport of the generic-point condition down
to the scheme below
(`AlgebraicGeometry.mem_genericPoints_asFiber_normalization_pullbackFst`) asks for the condition
over `Spec A`; the two agree because `Spec B ⟶ Spec A` is finite.

## Main results

* `AlgebraicGeometry.eq_of_specializes_of_base_eq_of_isIntegralHom`: two points of the source of
  an integral morphism related by a specialization and lying over the same point are equal.

## Implementation notes

The generic-point condition is used in the ambient form of
`AlgebraicGeometry.mem_genericPoints_asFiber_iff` — no proper generalization of the point lies
in the same fibre — in which the comparison of the two fibres is immediate: a generalization
lying in the `g ≫ i`-fibre lies in the `g`-fibre by the first result.

## References

* [Stacks Project, Tag 09IL](https://stacks.math.columbia.edu/tag/09IL)
* [Stacks Project, Tag 02NT](https://stacks.math.columbia.edu/tag/02NT)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X T S : Scheme.{u}}

/-- **The fibres of an integral morphism carry no nontrivial specializations.**  If `t ⤳ t'` and
the two points have the same image under an integral morphism, they are equal: `t'` lies in the
closure of `{t}` taken in the fibre, and that closure is `{t}` by Tag 02NT. -/
theorem eq_of_specializes_of_base_eq_of_isIntegralHom (i : T ⟶ S) [IsIntegralHom i] {t t' : T}
    (h : t ⤳ t') (hi : i.base t = i.base t') : t = t' := by
  have hF : i.asFiber t ⤳ (i.fiberHomeo (i.base t)).symm ⟨t', hi.symm⟩ := by
    change (i.fiberHomeo (i.base t)).symm ⟨t, rfl⟩ ⤳ _
    exact ((subtype_specializes_iff ..).2 h).map (i.fiberHomeo (i.base t)).symm.continuous
  simpa using (congrArg (i.fiberι (i.base t)) (Set.mem_singleton_iff.mp
    (specializes_iff_forall_closed.mp hF _
      (isClosed_singleton_asFiber_of_isIntegral i t) (Set.mem_singleton _)))).symm

end AlgebraicGeometry

end
