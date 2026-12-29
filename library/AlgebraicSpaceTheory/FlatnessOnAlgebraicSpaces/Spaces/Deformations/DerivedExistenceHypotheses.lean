/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Deformations/DerivedExistenceHypotheses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Preliminaries.CohomologyOfSheaves.SheafLevel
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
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
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubset

/-!
# The hypotheses of the generalized derived existence theorem

Tag 0DIR proposes a generalization of Grothendieck's existence theorem in its derived form for
algebraic spaces (Tag 0DIQ) in which the structure morphism `X → Spec A` is assumed only
separated and of finite presentation, and each `Kₙ` only pseudo-coherent relative to `Aₙ` and
supported on a closed subset of `Xₙ` proper over `Aₙ`. Its precise form and proof, for `X` flat,
are in `StacksFrontier.AlgebraicGeometry.Spaces.Deformations.DerivedExistenceSupported` and
`…DerivedExistenceSupportedAffine`; without flatness it fails
(`StacksFrontier.Examples.Spaces.DerivedExistenceNotFlat`).

What is proved here is the comparison of hypotheses on the geometry. In a situation of
Tag 0DIK the structure morphism `X → Spec A` is proper, hence separated, and is of finite
presentation, so the two conditions the generalization places on `X` hold; and every closed
subset of an infinitesimal base change `Xₙ` is proper over `Spec Aₙ`, because `Xₙ → Spec Aₙ`
is proper, so the support condition the generalization places on `Kₙ` holds for every `Kₙ`.

## Main results

* `AlgebraicGeometry.Space.isProperOver_of_isProper`: every closed subset of an algebraic
  space proper over `Y` is proper over `Y`.

## Implementation notes

Properness over a base of a closed subset of the points of an algebraic space is Tag 0CZD,
`AlgebraicGeometry.Space.IsProperOver`: properness of the reduced induced closed subspace on
that subset. Its inclusion into the ambient space is proper unconditionally, by
`AlgebraicGeometry.Space.isProper_ι_reducedClosedSubspace`, so the general statement is that
inclusion composed with a proper morphism, which is Tag 04XY.

The comparison here stops at the geometry. Pseudo-coherence relative to `Aₙ` is Tag 0CSY,
`AlgebraicGeometry.Space.IsRelativelyPseudoCoherent`, and its identification with
pseudo-coherence on `Xₙ` for a flat morphism locally of finite presentation (Tag 0DII) is
`AlgebraicGeometry.Space.isRelativelyPseudoCoherent_iff_isPseudoCoherent`; the comparison of the
condition the generalization places on `Kₙ` with the pseudo-coherence hypothesis of Tag 0DIK
through those results is not carried out in this file. The generalized theorem is stated and
proved elsewhere (see above).

## References

* [Stacks Project, Tag 0DIR](https://stacks.math.columbia.edu/tag/0DIR)
* [Stacks Project, Tag 0DIK](https://stacks.math.columbia.edu/tag/0DIK)
* [Stacks Project, Tag 0DIQ](https://stacks.math.columbia.edu/tag/0DIQ)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 04XY](https://stacks.math.columbia.edu/tag/04XY)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A closed subset of the points of an algebraic space proper over `Y` is proper over `Y`:
the inclusion of the reduced induced closed subspace is proper, and a composite of proper
morphisms is proper. -/
theorem isProperOver_of_isProper (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (hproper : IsProper B S hS f) (T : Set (points B S hS X)) (hT : _root_.IsClosed T) :
    IsProperOver B S hS hX hY f hf T hT :=
  isProper_comp' B S hS (reducedClosedSubspace B S hS X hX T hT).ι f hX hY
    (isProper_ι_reducedClosedSubspace B S hS X hX T hT) hproper

end AlgebraicGeometry.Space

end
