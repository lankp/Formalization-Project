/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Bivariant/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicSectionPullback
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPullback
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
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
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.ClassRule
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import SchemeTheory.Divisors.Chow.MeromorphicSheafComparison.GenericStalk
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Sheaves.CommRingCat
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import SchemeTheory.ChowHomologyAndChernClasses.ChernCap42.DivisorOfSection
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.GenericFibre

/-!
# Bivariant Chow classes

Let `(S, δ)` be the base situation of chapter 42 of the Stacks Project and let `f : X ⟶ Y` be a
morphism of schemes locally of finite type over `S`. A *bivariant class of degree `p` for `f`*
assigns to every morphism `g : T ⟶ Y` locally of finite type and every `k` an additive map

  `c ∩ - : A_k(T) ⟶ A_{k - p}(T ×_Y X)`,

compatibly with the three operations chapter 42 puts on Chow groups: proper pushforward
(Stacks 0GU8), flat pullback of fixed relative dimension (Stacks 0FVK), and the Gysin map of the
zero scheme of a section of an invertible module (Stacks 02TO). The group of all of them is
`A^p(X ⟶ Y)`, and that group is `DCAG.Chow.BivariantClass`, an abelian group under the
pointwise operations.

## Main definitions

* `DCAG.Chow.bivariantBaseChangeMap` — the map `T' ×_Y X ⟶ T ×_Y X` induced by `T' ⟶ T`.
* `DCAG.Chow.BivariantClass` — **Stacks 0B76**, the group `A^p(X ⟶ Y)` of bivariant classes of
  degree `p` for `f`.

## Main results

* `DCAG.Chow.BivariantClass.ext` — a bivariant class is determined by its cap operations.
* `DCAG.Chow.BivariantClass.zero_cap`, `add_cap`, `neg_cap`, `sub_cap`, `nsmul_cap`,
  `zsmul_cap` — the abelian group structure is the pointwise one.

## Implementation notes

### Modelling

The base change of `f : X ⟶ Y` along `g : T ⟶ Y` is the chosen categorical pullback
`pullback f g`, with `pullback.fst f g` its map to `X`; a cap operation therefore lands in
`chowGroup C (pullback.fst f g ≫ sX) (k - p)`. The compatibility axioms are stated for an
arbitrary morphism `h'` between two such pullbacks making the indicated square cartesian and
commuting with the maps to `X`, so they apply in particular to the canonical base-change map
`DCAG.Chow.bivariantBaseChangeMap`. In the Gysin axiom the identification of the base change of
the zero scheme `D ⊆ T` with the zero scheme `E` of the pulled-back section is recorded by an
isomorphism `e` over the ambient pullback, and the induced map on Chow groups is proper
pushforward along `e.hom`.

The flat axiom is an `HEq` because the flat pullback of a `k`-cycle has degree `k + r` while the
cap operation of degree `p` produces degree `(k + r) - p` on one side and `(k - p) + r` on the
other; these are the same integer and not the same term.

### The parameters threaded, and why

Each of the three operations a bivariant class must commute with is defined on Chow groups only
once the corresponding operation on cycles is known to preserve rational equivalence. The axioms
of `DCAG.Chow.BivariantClass` supply that from the theorems which prove it:

* Proper pushforward on Chow groups, `DCAG.Chow.properChowPushforward`, is taken with
  `DCAG.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper`, Stacks 02S2 for an
  arbitrary proper morphism over the base.
* Flat pullback on Chow groups, `DCAG.Chow.flatPullbackChow`, is taken with
  `DCAG.Chow.flatPullbackFactorsThroughRationalEquivalence_general`, Stacks 02S1, and the
  relative dimension of the base-changed morphism is
  `AlgebraicGeometry.RelativeDimension.of_isPullback`, Stacks 02NK.
* The Gysin map on Chow groups, `DCAG.Chow.gysinHomomorphismOnChow`, takes **data**: a
  `DCAG.Chow.FirstChernComponentClassRule`, the rule of Stacks 02SO. Data is the case where
  quantifying is *not* harmless, and the reason is the opposite of the one for a `Prop`:

  > For a `Prop` hypothesis, `(∀ h, P h) ↔ P h₀` by proof irrelevance, so quantifying is free.
  > For **data**, `∀ G, P G` is strictly **stronger** than `P G₀` — a `∀ G` class would have to
  > commute with every candidate component rule, including non-geometric ones, so it is a possibly
  > proper subgroup of `A^p(X ⟶ Y)`. Over-strengthening is as unfaithful to Stacks 0B76 as
  > weakening is. Parameterizing is the only shape in which
  > `DCAG.Chow.BivariantClass C G₀ sX sY f hf p` is *literally* `A^p(X ⟶ Y)` once the genuine
  > `G₀` exists. Hence: **data ⇒ parameter, `Prop` ⇒ quantify.**

  Quantifying *one* `GysinSystem` inside the field would not make the structure uninhabitable:
  it gives a coherent pair of Gysin maps at both sites, and the zero class satisfies the
  Gysin axiom using no property of `G` at all. The objection is over-strengthening, stated above.

  So the rule is a *parameter*: `DCAG.Chow.BivariantClass` takes a `DCAG.Chow.GysinSystem`,
  which supplies a rule and the Stacks 02TO vanishing uniformly in the test scheme, the
  invertible module and the degree. It must be *global* rather than per-scheme, and Stacks 0FDZ
  is what forces that: it maps `BivariantClass C G sX sY f hf p` to a product of
  `BivariantClass C G` at the *same* `G` over *different* schemes. Note also that `factors` is a
  Pi into `Prop`, hence itself a `Prop`, so with proof irrelevance and structure eta two
  `GysinSystem`s with the same `chern` are definitionally equal: the parameter's only real content
  is the 02SO data, and bundling `factors` costs nothing. Substituting the genuine first Chern
  class and the genuine Stacks 02TO recovers Stacks 0B76 verbatim — and that substitution is
  available: `DCAG.Chow.canonicalGysinSystem` is the system of the first Chern class rule of an
  invertible module with the Stacks 02TO vanishing supplied from
  `DCAG.Chow.gysinOfInvertibleFactorsThroughRationalEquivalence`, it is the only system carrying
  that rule, and `DCAG.Chow.CanonicalBivariantClass` is this group read against it, with nothing
  assumed.

  For the Gysin system of the first Chern class of an invertible module,
  `DCAG.Chow.gysinSystemOfInvertible`, the bivariant first Chern class of Stacks 0B77 is
  `DCAG.Chow.GenuineChern.firstChernClassBivariantClass`.

  `DCAG.Chow.gysinHomomorphism` takes its rule `chern` as a parameter in the same way, and so
  does `DCAG.Chow.ChernCapOperator`.
* That the pullback of an invertible module is invertible is Stacks 0B8L, the instance
  `DCAG.Divisors.pullback_isInvertible`; the Gysin axiom uses it for the pulled-back module.

### Why the two component compatibilities are not carried here

An arbitrary `GysinSystem` is not enough to **prove** Stacks 0B79 either, and it is
deliberately not made enough. The proper and the flat axiom of the Gysin bivariant class of 0B79
are Stacks 02TA and Stacks 0B71, and this repository has both only under an integral-component
compatibility: `DCAG.Chow.GysinCompatibleWithPushforward` and
`DCAG.Chow.GysinCompatibleWithFlatPullback`. Neither follows from `chern` and
`factors`: take `f = 𝟙 X`, `g = 𝟙 D`, `chern' = 0` and `chern W ≠ 0` for a `W` contained in
the zero scheme. So something has to supply
them, and there are three candidate places.

They are **not** further fields of `GysinSystem`. Both are `Prop`s, so bundling them would cost
nothing for inhabitation — by the proof-irrelevance argument that makes bundling `factors` free,
and the genuine first Chern class does satisfy them, that being exactly the integral-component
case of 02TA and of 0B71. The objection is scope. `GysinSystem` is a *parameter of*
`BivariantClass`, so a new field is a new hypothesis on **every** consumer of `BivariantClass`,
including the ones with no use for it: the abelian group structure below, and Stacks 0B7H, whose
source proof invokes only Stacks 02U7, 02U9, 02U8 and 0B7G. Strengthening a shared parameter
weakens every downstream theorem at once, and silently.

They are **not** `∀`-quantified inside `cap_properPushforward` and `cap_flatPullbackChow`
either. Those fields are the axioms of Stacks 0B76, and a hypothesis added to an axiom *enlarges*
the group, so `BivariantClass` would cease to be `A^p(X ⟶ Y)`.

So they belong to the declarations that need them:
`DCAG.Chow.gysinHomomorphism_properPushforward` and
`DCAG.Chow.gysinHomomorphism_flatPullback` carry them as hypotheses, and the construction of
Stacks 0B79 discharges them for the first Chern class rule. Neither `GysinSystem` nor
`BivariantClass` changes. Read that way, the rule above says to quantify a `Prop` at the use
site, not to move it into the definition of the group.

The Gysin bivariant class of Stacks 0B79 is constructed downstream, as
`DCAG.Chow.gysinBivariantClass`, at the Gysin system `DCAG.Chow.gysinSystemOfInvertible` of
the first Chern class rule. There the two component compatibilities hold outright, and the
Gysin axiom is the commutation of two Gysin maps, proved from the key formula of Stacks 0AYC.

### Where `@[stacks 0B76]` sits

The covering set of Stacks 0B76 is the definition of `A^p(X ⟶ Y)` together with its abelian group
structure, and all of it is here: `DCAG.Chow.BivariantClass`, its extensionality lemma, and the
six lemmas recording that the group operations are the pointwise ones. Each of those carries
`@[stacks 0B76]` with a sub-label.

Every one of them carries the `DCAG.Chow.GysinSystem` parameter discussed above, and the
sub-labels say so. That parameter is not a weakening: as argued above, substituting the genuine
first Chern class and the genuine Stacks 02TO recovers Stacks 0B76 verbatim, and `GysinSystem` is
*data*, so parameterizing — rather than quantifying — is the only shape in which
`DCAG.Chow.BivariantClass C G₀ sX sY f hf p` is literally `A^p(X ⟶ Y)`.

The genuine `G₀` is `DCAG.Chow.canonicalGysinSystem`, and
`StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Canonical` builds it and reads this group against
it as `DCAG.Chow.CanonicalBivariantClass`, with the Stacks 02S1 and 02S2 binders of the two
axioms discharged. That declaration carries `@[stacks 0B76]` for the unrestricted form; the
sub-labels here name the parameters the declarations in this file carry.

## References

* [Stacks Project, Tag 0B76](https://stacks.math.columbia.edu/tag/0B76)
* [Stacks Project, Tag 0GU8](https://stacks.math.columbia.edu/tag/0GU8)
* [Stacks Project, Tag 0FVK](https://stacks.math.columbia.edu/tag/0FVK)
* [Stacks Project, Tag 02TO](https://stacks.math.columbia.edu/tag/02TO)
* [Stacks Project, Tag 02SO](https://stacks.math.columbia.edu/tag/02SO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Chow

/-! ### Base change of the chosen pullback -/

/-- The map `T' ×_Y X ⟶ T ×_Y X` between two base changes of `f : X ⟶ Y` induced by a morphism
`h : T' ⟶ T` of their bases. -/
abbrev bivariantBaseChangeMap {X Y T T' : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y) (h : T' ⟶ T) :
    pullback f (h ≫ g) ⟶ pullback f g :=
  pullback.map f (h ≫ g) f g (𝟙 X) h (𝟙 Y) (by simp) (by simp)

/-! ### Bivariant classes -/

variable (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S)
  [LocallyOfFiniteType sX] (sY : Y ⟶ C.S) [LocallyOfFiniteType sY] (f : X ⟶ Y)
  [LocallyOfFiniteType f] (hf : f ≫ sY = sX) (p : ℤ)

/-- The canonical map between two base changes of `f : X ⟶ Y` is itself a base change: the square
it forms with the two projections to the test schemes is cartesian. -/
public theorem isPullback_bivariantBaseChangeMap {X Y T T' : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y)
    (h : T' ⟶ T) :
    IsPullback (pullback.snd f (h ≫ g)) (bivariantBaseChangeMap f g h) h (pullback.snd f g) := by
  refine (IsPullback.of_hasPullback (pullback.snd f g) h).flip.of_iso
    (pullbackLeftPullbackSndIso f g h) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · refine (pullback.hom_ext ?_ ?_).symm
    · simp [bivariantBaseChangeMap, pullback.map]
    · simp only [bivariantBaseChangeMap, pullback.map, Category.comp_id, Category.assoc,
        pullback.lift_snd, pullbackLeftPullbackSndIso_hom_snd_assoc, Iso.refl_hom]
      exact pullback.condition.symm
  · simp
  · simp

end DCAG.Chow

end
