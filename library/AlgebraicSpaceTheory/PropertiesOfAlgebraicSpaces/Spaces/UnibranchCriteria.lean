/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UnibranchCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Topology.Irreducible
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import SchemeTheory.MoreOnMorphisms.Henselization
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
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
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselizationColimit
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Etale.FinitelyPresentable
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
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
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.SetTheory.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.EtaleSiteOfFppfSite

/-!
# Criteria for one branch at a point of an algebraic space

Five conditions on a point `x` of an algebraic space `F` are equivalent: the local ring of
every étale scheme chart at every point above `x` has a unique minimal prime; every such
chart has a unique irreducible component through every such point; those local rings are
unibranch; they are geometrically unibranch; and the étale local ring of `F` at every
geometric point above `x` has a unique minimal prime.

The fourth condition is `AlgebraicGeometry.Space.IsGeometricallyUnibranchAt`, which is the
definition of geometric unibranchness at a point of an algebraic space, so the equivalence is
what makes that definition agree with the other four branch criteria.

## Implementation notes

The chosen big fppf site presents the points of a scheme chart by the field-valued points of
its represented presheaf, so the two quantifiers of each condition — over étale charts of `F`,
and over the field-valued points of a chart lying over `x` — express the source's quantifiers
over schemes étale over the algebraic space and over their points above `x`.

The cycle of implications is (1) ↔ (2) → (4) → (3) → (1) together with (4) ↔ (5). The first
equivalence is the correspondence between the irreducible components of a scheme through a
point and the minimal primes of its local ring there, which on an affine chart is Tag 00ET.
The implication (2) → (4) is the étale-neighbourhood criterion for geometric unibranchness of
a scheme (Tag 0CB4): an étale neighbourhood of a point of a chart of `F` is refined by an
open subscheme of a smaller chart of `F`, and condition (2) for that chart bounds the branches
of the neighbourhood. The equivalence (4) ↔ (5) is Tag 06DM applied through Tag 04KF, which
identifies the étale local ring of `F` at a geometric point with a strict henselization of the
local ring of a chart.

## References

* [Stacks Project, Tag 06DK](https://stacks.math.columbia.edu/tag/06DK)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Space

/-! ### Chart points of a geometric point -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Field-valued points of a represented presheaf with the same underlying scheme point
define the same point of that presheaf. -/
theorem class_eq_class_of_schemePoint_eq (U : BigFppfOver B S hS)
    (p q : FieldValuedPoint B S hS (yoneda.obj U))
    (h : schemePoint B S hS U p = schemePoint B S hS U q) :
    p.class B S hS (yoneda.obj U) = q.class B S hS (yoneda.obj U) :=
  injective_pointsToScheme B S hS U h

end AlgebraicGeometry.Space

end
