/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/DenominatorQuotients/ComponentOrder.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Divisors.IdealSheafSections
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated
public import SchemeTheory.Schemes.Glueing.ProjectiveLineUniversallyClosed
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
public import Mathlib.Algebra.MvPolynomial.Equiv
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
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
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.MorphismsOfSchemes.Support.FibreStalkBridges
public import Preliminaries.CommutativeAlgebra.Length.SemilinearTransfer

/-!
# The order of vanishing in the residue ring of a minimal prime is the order on the component

Let `X` be a scheme, `ξ` a point and `q` a prime of the local ring `A = 𝒪_{X, ξ}`. The length
formula of [Stacks, Tag 02QH] produces, for each minimal prime `q` of `A`, the order of vanishing
`Ring.ord (A ⧸ q)` of the image of a germ; part (4) of [Stacks, Tag 02SW] states its right-hand
side in terms of the order of vanishing *on the irreducible component* that `q` indexes. This
file identifies the two rings in which those two orders are taken.

The component is the reduced closed subscheme supported on the closure of
`η = X.fromSpecStalk ξ q`, and
`DCAG.Chow.idealStalk_vanishingIdeal_closure_fromSpecStalk` says that the stalk of its ideal
sheaf at `ξ` is exactly `q`. So `A ⧸ q` is the quotient of `A` by the stalk of that ideal sheaf,
which `AlgebraicGeometry.Scheme.IdealSheafData.subschemeStalkRingEquiv` identifies with the local
ring of the component at the point above `ξ`. Transporting `Ring.ord` across that ring
isomorphism is the content here, and the result is hypothesis-free: no Noetherian, integral or
dimension assumption appears, because none appears in the statements being composed.

## Main results

* `Ring.ord_ringEquiv` — the order of vanishing is invariant under a ring isomorphism. Mathlib's
  `Ring.ord` API has `ord_mul`, `ord_pow`, `ord_eq_of_associated` and the rest, but no
  congruence under a `RingEquiv`.

What is **not** here is the passage from `Ring.ord` on the component to
`AlgebraicGeometry.Scheme.ord`, the order of vanishing of the rational function the section
represents: that is `DCAG.Chow.ord_eq_ringOrd_germ`, which wants `[IsIntegral]` on
the component — free, by
`AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure` — and
`coheight ξ = 1` *on the component*, which is not free and is the one hypothesis this route still
owes. See the implementation notes.

## Implementation notes

**Two spellings of the stalk of an ideal sheaf are in the tree and there was no bridge.**
`AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal` (in
`SchemeTheory.MorphismsOfSchemes.Support.FibreStalkBridges`) is an `⨆` over the subtype
`{U : X.affineOpens // x ∈ U}`, while `AlgebraicGeometry.IdealSheafData.stalk` (in
`SchemeTheory.Divisors.FittingIdeals.Basic`) is the same supremum written as an
iterated `⨆ (U) (hx : x ∈ U)`. They are equal by `iSup_subtype'` and nothing more, but each has
its own consumers — the subscheme stalk comparison is stated for the first and the
minimal-primes correspondence for the second — so the bridge is what lets the two be composed.
It is proved here because it is needed here; it belongs with one of the two definitions, and a
reader consolidating this area should move it.

**`Ring.ord` has no congruence under a ring isomorphism in Mathlib**, which is what forces
`Ring.ord_ringEquiv`. It is proved from `Module.length_eq_of_surjective_of_addEquiv` — the
semilinear length transfer of `Preliminaries.CommutativeAlgebra.Length.SemilinearTransfer` — applied
to the
quotient isomorphism `Ideal.quotientEquiv`, since `Ring.ord R x` is by definition
`Module.length R (R ⧸ Ideal.span {x})`. `LinearEquiv.length_eq` is not enough on its own: the two
lengths are taken over *different* rings, so the transfer has to move the scalars as well as the
module.

**The remaining hypothesis.** `DCAG.Chow.ord_eq_ringOrd_germ` takes `coheight ξ = 1` in the
component, which is where the one-dimensionality of the local ring enters on that side. In the
situation of part (4) of [Stacks, Tag 02SW] what is available is
`ringKrullDim 𝒪_{X, ξ} = 1`, from
`DCAG.Chow.StalkLocalSituation.ringKrullDim_stalk_eq_one_of_mem_isNowhereDense`, and the
component's local ring at `ξ` is `𝒪_{X, ξ} ⧸ q` for a *minimal* `q` — so its Krull dimension is
at most one, and the question is whether it is exactly one. That is not proved here and is not
assumed here: the statements above are hypothesis-free and stop short of `Scheme.ord` precisely
so that the hypothesis is not smuggled in.

The compatibility of the subscheme comparison with the projection,
`AlgebraicGeometry.Scheme.IdealSheafData.subschemeStalkRingEquiv_toSubschemeStalk`, holds by
`rfl`, so the two `Ring.ord`s are compared at the same element without a further bridge.

## References

* [Stacks Project, Tag 02SW](https://stacks.math.columbia.edu/tag/02SW)
* [Stacks Project, Tag 02QH](https://stacks.math.columbia.edu/tag/02QH)
* [Stacks Project, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- **The order of vanishing is invariant under a ring isomorphism.** Mathlib's `Ring.ord` API
has no congruence under a `RingEquiv`; this is it, proved by transporting the length of the
quotient by the principal ideal along the induced quotient isomorphism. -/
theorem Ring.ord_ringEquiv {R T : Type*} [CommRing R] [CommRing T] (φ : R ≃+* T) (x : R) :
    Ring.ord R x = Ring.ord T (φ x) := by
  have hspan : Ideal.span {φ x} = (Ideal.span {x}).map (φ : R →+* T) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  change Module.length R (R ⧸ Ideal.span {x}) = Module.length T (T ⧸ Ideal.span {φ x})
  refine Module.length_eq_of_surjective_of_addEquiv (φ : R →+* T) φ.surjective
    (Ideal.quotientEquiv (Ideal.span {x}) (Ideal.span {φ x}) φ hspan).symm.toAddEquiv ?_
  intro r n
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective n
  change Ideal.Quotient.mk (Ideal.span {x}) (φ.symm (φ r * m)) =
    Ideal.Quotient.mk (Ideal.span {x}) (r * φ.symm m)
  rw [map_mul, φ.symm_apply_apply]

end
