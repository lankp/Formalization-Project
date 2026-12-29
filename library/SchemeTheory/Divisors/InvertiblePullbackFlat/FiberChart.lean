/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/FiberChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.SurjectiveOnStalks
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Mathlib.RingTheory.Localization.AsSubring
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import SchemeTheory.MoreOnMorphisms.FibreStalk
import Preliminaries.Tags.StacksAttribute

/-!
# Fibre rings of a stalk map, from integrality of the fibres

The penultimate paragraph of Stacks Tag 0BD7 is applied in the source to
`Spec 𝒪_{X, x} → Spec 𝒪_{Y, y}`, and
`StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/StalkGenerator.lean` reduces its primality
hypothesis to: *every fibre ring `Ideal.Fiber 𝔭 𝒪_{X, x}` is a domain*, for `𝔭` an arbitrary
prime of `𝒪_{Y, y}`. `FiberLocalization.lean` crosses that ring with the fibre ring of an affine
chart, leaving the chart itself. This file supplies the chart, and with it the hypothesis.

The chart is a pair of affine opens `x ∈ U` of `X` and `y = f x ∈ V` of `Y` with `f(U) ⊆ V`
(`AlgebraicGeometry.exists_affine_chart_mem`); no point of `Y` other than `f x` has to be
arranged, because the point `y'` whose fibre carries the integrality hypothesis is a
generalization of `y` and so lies in every open containing `y`.

Two things then have to be proved, and the second is the one that is not formal.

* The fibre ring `Ideal.Fiber 𝔮 Γ(X, U)` of the chart, for `𝔮` a prime of `Γ(Y, V)`, is the ring
  of the scheme-theoretic fibre `X_{y'} ∩ U`, hence a domain when `X_{y'}` is integral. The
  identification is `AlgebraicGeometry.specMapFiberIsoSpecFiberRing` together with two
  comparisons of fibres: `AlgebraicGeometry.fiberCompIsoFiber`, the fibre of `g` is the fibre of
  `g ≫ m` for `m` an open immersion, and `AlgebraicGeometry.fiberCompι`, the fibre of `j ≫ f` is
  an *open subscheme* of the fibre of `f` for `j` an open immersion. The two applied to
  `Spec Γ(X, U) → Spec Γ(Y, V) → Y` and `Spec Γ(X, U) → X → Y` — the same morphism, by
  `AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec` — exhibit `Spec (Ideal.Fiber 𝔮 Γ(X, U))`
  as an open subscheme of `f.fiber y'`, and integrality passes to a *nonempty* open subscheme
  (`AlgebraicGeometry.isIntegral_of_isOpenImmersion`).

* That open subscheme is nonempty. This is **not** automatic: `Ideal.Fiber 𝔮 Γ(X, U)` is the
  **zero ring** whenever `X_{y'}` misses `U`, and the zero ring is not a domain, so no citation
  of integrality can prove the chart step by itself. The nonvanishing is threaded through from
  the *stalks*, inside
  `Ideal.forall_isDomain_fiber_of_forall_isDomain_fiber_of_isLocalization`:
  Mathlib's instance `Module.FaithfullyFlat.rTensor_nontrivial`, at the faithfully flat map
  `𝒪_{Y, y} → 𝒪_{X, x}` of a flat morphism, gives `Ideal.Fiber 𝔭 𝒪_{X, x} ≠ 0`,
  `Ideal.fiberComapRingEquivOfIsLocalization` carries that to `Ideal.Fiber 𝔮 𝒪_{X, x}`, and
  `Ideal.nontrivial_fiber_of_nontrivial_fiber` descends it along
  `Ideal.Fiber 𝔮 Γ(X, U) → Ideal.Fiber 𝔮 𝒪_{X, x}`. Geometrically: `Spec 𝒪_{X, x} → Spec 𝒪_{Y, y}`
  is surjective, so some point of `X_{y'}` is a generalization of `x`, and a generalization of `x`
  lies in every open containing `x`. So the chart has to supply integrality of the fibre ring
  only where that ring is nonzero, and that is exactly the hypothesis the `∀`-form of
  `FiberLocalization.lean` asks for.

## Main results

* `AlgebraicGeometry.germ_stalkMap_appLE`: the square `Γ(Y, V) → Γ(X, U) → 𝒪_{X, x}` equals
  `Γ(Y, V) → 𝒪_{Y, f x} → 𝒪_{X, x}`, which is the compatibility of the two scalar towers of the
  chart.

## Implementation notes

`Ideal.forall_isDomain_fiber_of_forall_isDomain_fiber_of_isLocalization`
(`FiberLocalization.lean`) asks for integrality of the chart's fibre ring **only at the primes of
`Γ(Y, V)` where that ring is nonzero**, and the guard is what makes it usable here. Quantified
over *every* prime of `Γ(Y, V)` the hypothesis would be not merely unproved but **false** for a
general chart — for a prime outside the image of `Spec Γ(X, U) → Spec Γ(Y, V)` the fibre ring is
the zero ring, and `Ideal.surjective_comap_of_forall_isDomain_fiber` shows the unguarded form is
equivalent to a surjectivity the tag's hypotheses do not provide. With the guard,
`AlgebraicGeometry.isDomain_fiber_appLE_of_isIntegral_fiber` is the hypothesis verbatim and
`AlgebraicGeometry.forall_isDomain_fiber_stalkMap_of_chart` is one application of it; the
threading of the nonvanishing from the stalks down to the chart happens once, inside that
theorem, instead of being repeated at each consumer.

`IsIso (m.residueFieldMap v)` and `IsIso (m.stalkMap v)` are **not** found by instance search
when `m` is `hV.fromSpec` and `v : PrimeSpectrum Γ(Y, V)`, even with `IsOpenImmersion hV.fromSpec`
in the local context: the point's type has to be unfolded to `↥(Spec Γ(Y, V))` for Mathlib's
instance to apply, and that unfolding is not available to instance search. Both resolve for a
variable `v : V'` of the morphism's own source. So `fiberCompIsoFiber` takes `[IsOpenImmersion m]`
and derives the two inside its proof, rather than taking them as binders; the same statement with
`[Mono m] [IsIso (m.residueFieldMap v)]` as binders cannot be applied at the chart at all.

`IsIso (asIso g).inv` is **not** found by instance search, though `IsIso` of the `hom` of an
isomorphism bound to a **declared type** is — so `AlgebraicGeometry.forall_isIntegral_fiber_id`
names the isomorphism `Spec κ(y) ≅ (𝟙 X).fiber y` with its type written out and applies
`AlgebraicGeometry.IsIntegral.of_isIso` to `e.hom`. The direct
`IsIntegral.of_isIso (asIso g).inv` and `IsIntegral.of_isIso (asIso g).symm.hom` both fail with
`synthInstanceFailed`, while the bare `IsIso (pullback.snd (𝟙 X) _)` is `inferInstance`.

`AlgebraicGeometry.IsOpenImmersion.of_isIso` cannot fire as an instance: its section variables
leaked, so it carries an unrelated `[IsOpenImmersion f]` for an `f` with the same target.
`CategoryTheory.MorphismProperty.RespectsIso.precomp` is used instead, with the isomorphism given
explicitly — passed as `_` it is a metavariable when `IsIso` is sought and the search fails.

Nothing here states a clause of Tag 0BD7: these are statements about `Ideal.Fiber` and about
comparisons of scheme-theoretic fibres, each carrying hypotheses the tag does not (a chart, or a
point of `X`). The tag attribute is therefore withheld from every declaration below.

## References

* [Stacks Project, Tag 0BD7](https://stacks.math.columbia.edu/tag/0BD7)
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

/-- **The chart's two scalar towers agree.** For `U ≤ f ⁻¹ᵁ V` and `x ∈ U`, the composite
`Γ(Y, V) → 𝒪_{Y, f x} → 𝒪_{X, x}` is the composite `Γ(Y, V) → Γ(X, U) → 𝒪_{X, x}`. It is
`AlgebraicGeometry.Scheme.Hom.germ_stalkMap` read through the restriction that turns `f.app V`
into `f.appLE V U e`. -/
theorem germ_stalkMap_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens)
    (e : U ≤ f ⁻¹ᵁ V) (x : X) (hx : x ∈ U) :
    Y.presheaf.germ V (f x) (e hx) ≫ f.stalkMap x =
      f.appLE V U e ≫ X.presheaf.germ U x hx := by
  rw [Scheme.Hom.appLE, Category.assoc, X.presheaf.germ_res]
  exact Scheme.Hom.germ_stalkMap f V x (e hx)

end AlgebraicGeometry

end
