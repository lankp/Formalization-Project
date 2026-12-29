/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/PointTwistDown.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.Varieties.ClosedLift.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Smooth
public import SchemeTheory.AlgebraicCurves.LinearSeriesMorphism
public import SchemeTheory.Divisors.EffectiveCartier.SumSequence
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.Basic
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Jacobson.Criteria
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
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
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Topology.Sheaves.Presheaf
public import Std.Tactic.BVDecide.Normalize.Prop
public import SchemeTheory.PropertiesOfSchemes.JacobsonPuncturedSpectrum.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.Varieties.ProperSectionsGeom.ReducedSections
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs

/-!
# Twisting down by a nonsingular closed point

Let `k` be an algebraically closed field, let `X` be a proper curve over `k` and let `ℒ` be an
invertible `𝒪_X`-module with a nonzero global section. This file performs the geometric step of
the induction of [Stacks, Tag 0B8Z](https://stacks.math.columbia.edu/tag/0B8Z): it produces a
closed point `x` of `X` at which `𝒪_{X,x}` is regular and at which some global section of `ℒ`
does not vanish, and, writing `i : Z ⟶ X` for the reduced closed subscheme `{x}`, the short
exact sequence

`0 ⟶ ℐ ⊗ ℒ ⟶ ℒ ⟶ i_* i^* ℒ ⟶ 0`

together with the two facts about its right-hand term that the induction consumes:
`dim_k H⁰(Z, i^* ℒ) = 1`, and some class of `H⁰(X, ℒ)` has nonzero image in `H⁰(X, i_* i^* ℒ)`.

## The source's three sentences, and where each goes

> *Let `U ⊆ X` be the nonempty open subset of nonsingular points studied in Lemma 33.25.8. Let
> `s ∈ H⁰(X, ℒ)` be nonzero. There exists a closed point `x ∈ U` such that `s` does not vanish
> in `x`.*

`U` is `{x | InfinitesimalLifting.SmoothAt f x}`, which is open and dense by [Stacks, Tag 0B8X]
(`AlgebraicGeometry.isOpen_smoothAt_locus` and `AlgebraicGeometry.dense_smoothAt_locus`; `k` is
perfect, being algebraically closed, and `X` is reduced, being a variety). The nonvanishing locus
`X_s` of a nonzero global section of an invertible module on an integral scheme is a nonempty
open (`AlgebraicGeometry.nonempty_nonvanishingLocus_of_ne_zero` and
`DCAG.SheafOfModules.isOpen_nonvanishingLocus`, [Stacks, Tag 01CY]), so `U ∩ X_s` is nonempty,
and it contains a closed point because a scheme of finite type over a field is Jacobson
([Stacks, Tag 02J6], `AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace`).

> *Let `ℐ` be the ideal sheaf of `i : x → X` as in Lemma 33.43.8. Look at the short exact
> sequence `0 → ℐ ⊗ ℒ → ℒ → i_* i^* ℒ → 0`.*

`ℐ` is `Scheme.IdealSheafData.vanishingIdeal {x}` and its invertibility is items (4) and (5) of
[Stacks, Tag 0B8Y], which over a perfect field are equivalent to smoothness at `x`
(`AlgebraicGeometry.smoothAt_closedPoint_tfae_of_isCurve_of_perfectField`). The sequence is
`DCAG.Divisors.exists_shortExact_invertibleTwist`: the ideal sequence of the closed subscheme
tensored by `ℒ`, with its right-hand term identified by the projection formula of
[Stacks, Tag 0FZE] for a closed immersion.

> *Observe that `H⁰(X, i_*i^*ℒ) = H⁰(x, i^*ℒ)` has dimension `1` as `x` is a `k`-rational point
> (`k` is algebraically closed). Since `s` does not vanish at `x` we conclude that
> `H⁰(X, ℒ) → H⁰(X, i_*i^*ℒ)` is surjective.*

The dimension count is `AlgebraicGeometry.finrank_cohomologyOverField_pullback_eq_one` below. `Z`
is a one-point scheme, so the invertible module `i^* ℒ` on it is trivial
(`DCAG.SheafOfModules.nonempty_iso_unit_of_discreteTopology`) and the count reduces to
`dim_k Γ(Z, 𝒪_Z) = 1`. That is where algebraic closedness is consumed: `Z` is an integral scheme
proper over `k`, so `Γ(Z, 𝒪_Z)` is a domain, finite over `k` by [Stacks, Tag 0BUG] clause (1),
hence a finite integral extension of `k`, hence `k` itself.

The nonvanishing of the image of `s` is
`AlgebraicGeometry.app_top_unit_ne_zero_of_mem_nonvanishingLocus` below: the nonvanishing locus
of a global section pulls back to the nonvanishing locus of its pullback
([Stacks, Tag 0H78], `DCAG.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff`), the
pullback of `s` along `i` *is* the image of `s` under the unit `ℒ ⟶ i_* i^* ℒ` read on global
sections, and a section whose nonvanishing locus is nonempty has a nonzero germ. Surjectivity
itself is not asserted here: the induction derives it from a nonzero class and the dimension
count, in `AlgebraicGeometry.finrank_cohomologyOverField_zero_add_one_eq_of_shortExact`.

## Implementation notes

**The conclusion is stated as one existential**, in the shape the induction of
`library/SchemeTheory/Varieties/Curves/PrescribedLowCohomology.lean` consumes: a closed immersion
`i`, an invertible `ℒ'`, maps `α` and `β`, short exactness of `0 ⟶ ℒ' ⟶ ℒ ⟶ i_* i^* ℒ ⟶ 0`, the
dimension count on `Z`, and a class with nonzero image. Nothing is claimed about `ℒ'` beyond
invertibility; it is `ℐ ⊗ ℒ`.

**Four spellings of one category meet here and the crossings are definitional.** The exact sequence
is stated over `SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))` and the
cohomology over `AlgebraicGeometry.Scheme.Modules`; the two are the same type, by
`DCAG.SchemeCohomology.ringSheaf_ringedSpace`, and the pushforward and pullback functors agree on
the nose (`DCAG.SchemeCohomology.modulePushforward_hom`, `AlgebraicGeometry.pullback_scheme_eq`).
Likewise the invertibility predicate is written at `X.sheaf.obj X.ringCatSheaf.property`, at
`X.presheaf (structureSheafRing X.toRingedSpace).property` and at `Z.presheaf …`, and these are the
same proposition. Instance search does not cross any of them, so every crossing below is an `exact`
or a `have` at the target shape.

**The nonvanishing locus is used in two spellings.** `DCAG.SheafOfModules.nonvanishingLocus`
takes an `L.sections` and `DCAG.Ample.nonvanishingLocus` a `Γ(L, ⊤)`; they are the same set by
`AlgebraicGeometry.nonvanishingLocus_sectionsOfTop_eq`, which is used once, to carry the openness
and nonemptiness of the first to the second, in which [Stacks, Tag 0H78] is stated.

## References

* [Stacks Project, Tag 0B8Z](https://stacks.math.columbia.edu/tag/0B8Z)
* [Stacks Project, Tag 0B8X](https://stacks.math.columbia.edu/tag/0B8X)
* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 02J6](https://stacks.math.columbia.edu/tag/02J6)
* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The section does not vanish on the point -/

/-- **The source's sentence "`s` does not vanish at `x`", read on `H⁰`.** For `i : Z ⟶ X` a
morphism of schemes and `s` a global section of a module `ℒ` on `X` whose nonvanishing locus
meets the image of `i`, the image of `s` under the unit `ℒ ⟶ i_* i^* ℒ` on global sections is
nonzero.

The image of `s` under the unit, over `⊤`, *is* the pullback of `s`, so the nonvanishing locus of
the one is the preimage of the nonvanishing locus of the other, [Stacks, Tag 0H78]; a section
whose nonvanishing locus is inhabited has a nonzero germ there. -/
public theorem app_top_unit_ne_zero_of_mem_nonvanishingLocus {Z : Scheme.{u}} (i : Z ⟶ X)
    (L : X.Modules) (s : Γ(L, ⊤)) (z : Z)
    (hz : i.base z ∈ DCAG.Ample.nonvanishingLocus L s) :
    (Scheme.Modules.Hom.app
      ((modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app L) ⊤) s ≠ 0 := by
  have hne := DCAG.Ample.Γgerm_ne_zero_of_mem_nonvanishingLocus
    ((DCAG.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff i L s z).mpr hz)
  intro hc
  exact hne (by
    rw [show DCAG.NonvanishingPullback.pullbackGlobalSection i L s = 0 from hc, map_zero])

end AlgebraicGeometry

end
