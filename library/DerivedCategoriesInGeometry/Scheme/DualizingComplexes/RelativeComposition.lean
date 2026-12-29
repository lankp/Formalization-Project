/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/RelativeComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Module.Presentation.Finite
public import Mathlib.Algebra.Module.Presentation.Tensor
public import Mathlib.Basic.Finite.Sum
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsComp
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.Perfect.Lifting
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Algebra.Module.StablyFree.Basic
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
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Algebra.Polynomial.Div
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Composition
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import Preliminaries.MoreOnAlgebra.Absolute
public import Preliminaries.MoreOnAlgebra.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Composing relative dualizing complexes: the diagonal of a composite

Let `R → A → B` be flat ring maps of finite presentation, let `K_{A/R}` be a relative dualizing
complex for `R → A` and `K_{B/A}` one for `A → B`, both in the sense of [stacks 0E2C],
`Dualizing.IsRelativeDualizingComplex`.  [stacks 0E2H] asserts that
`K = K_{A/R} ⊗ᴸ_A K_{B/A}` is a relative dualizing complex for `R → B`.

**[stacks 0E2H] is not proved here, and nothing in this file carries its attribute.**  What is
proved is the part of the argument that is unconditional: the relative diagonal of the composite
factors through the relative diagonal of `A → B`, and both the derived base change along the
left coprojection and derived Hom from the diagonal are computed in two steps along that
factorisation.  That reduces the diagonal condition of [stacks 0E2C] for `R → B` to a single
isomorphism, which is isolated as the hypothesis of
`Dualizing.diagonalDerivedHom_of_diagonalQuotientIso`.  The last section of this docstring
records why that isomorphism is not available, and the witness that defeats every invertibility
criterion the library has for it.

## Main definitions

* `Dualizing.diagonalQuotient` — the surjection `B ⊗[R] B → B ⊗[A] B`.
* `Dualizing.diagonalBaseMap` — the map `A ⊗[R] A → B ⊗[R] B` of diagonals.

## Main results

* `Dualizing.totalDerivedExtensionScalarsSingleIsoOfFlat` — derived extension of scalars along a
  flat ring map carries a module in degree zero to its base change in degree zero; and
  `Dualizing.diagonalDerivedExtensionSingleIso`, the case of `D → C` at the diagonal `A`, which
  identifies the derived base change of `A[0]` with `C'[0]`.  `Dualizing.diagonalPushoutEquiv`
  supplies the module-level input through `Dualizing.diagonalPushoutModuleEquiv`, the `C`-linear
  form `C ⊗[D] A ≅ C'`.

## Why the source's route is not taken

[stacks 0E2H] is proved in the source by reducing to a Noetherian base with [stacks 02JO] and
[stacks 0E2D], [stacks 0E2E], [stacks 0E2F], and then identifying `K_{A/R} ≅ φ^!(R)`,
`K_{B/A} ≅ ψ^!(A)` and `φ^!(R) ⊗ᴸ_A ψ^!(A) ≅ (ψ ∘ φ)^!(R)` by [stacks 0BZU] and [stacks 0BZT].
In this library [stacks 0BZT] is available only for a surjective second map, and [stacks 0BZU]
is unconditional but only at module universe equal to the ring universe
(`Dualizing.PolynomialPresentation.nonempty_upperShriekFunctor_iso_derivedTensorProduct`, with
its carried conclusion of [stacks 0BZE] discharged); [stacks 0E2D] and [stacks 0E2F] each carry a
documented open hypothesis (`hdiag`, respectively `Dualizing.DiagonalDerivedHomBaseChange`).  So
that route cannot be assembled.  The route below goes straight from the definition
[stacks 0E2C], and carries nothing.

## The direct route, and the one step that is missing

Write `C = B ⊗[R] B`, `C' = B ⊗[A] B` and `D = A ⊗[R] A`, and let `p : B → C` and `p' : B → C'`
be the left coprojections.  The diagonal `Δ_{B/R} : C → B` factors as
`C --f--> C' --Δ_{B/A}--> B` with `f = Dualizing.diagonalQuotient`
(`Dualizing.lmul'_comp_diagonalQuotient`), and `p' = f ∘ p`
(`Dualizing.diagonalQuotient_comp_includeLeftRingHom`).  Hence, by [stacks 0C0F] and by
transitivity of derived extension of scalars,

`RHom_C(B, K ⊗ᴸ_B C) = RHom_{C'}(B, RHom_C(C', K ⊗ᴸ_B C))`  and  `K ⊗ᴸ_B C'
  = (K ⊗ᴸ_B C) ⊗ᴸ_C C'`,

which are `Dualizing.derivedHomDiagonalCompIso` and `Dualizing.diagonalDerivedExtensionCompIso`.
So the diagonal condition for `R → B` at `K` follows from the one for `A → B` at `K_{B/A}` as
soon as

  (★)  `RHom_C(C', K ⊗ᴸ_B C) ≅ K_{B/A} ⊗ᴸ_B C'`,

and that is exactly the hypothesis of
`Dualizing.diagonalDerivedHom_of_diagonalQuotientIso`.

**(★) is a projection formula at a base-change square, with a twist that has no Tor-amplitude
bound.**  Indeed `C' = C ⊗_D A`, so `f` is the base change of `Δ_{A/R} : D → A` along `D → C`,
and `C` is flat over `D` because `B` is flat over `A`.  Writing
`K ⊗ᴸ_B C ≅ (K_{A/R} ⊗ᴸ_A C) ⊗ᴸ_C Y` with `Y = K_{B/A} ⊗ᴸ_B C`, the *untwisted* half of (★),

  `RHom_C(C', K_{A/R} ⊗ᴸ_A C) ≅ C'`,

is [stacks 0A6A] (3) — `DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange`, flat case —
applied at `D → C`: the internal-Hom source is the diagonal `A`, pseudo-coherent over `D` by
`Dualizing.isPseudoCoherent_diagonal`, the target is bounded below because `K_{A/R}` is
`R`-perfect, and `D → C` is flat.  **That derivation is carried out**, as
`Dualizing.nonempty_internalHom_diagonalQuotient_untwisted` of
`StacksFrontier.RingTheory.Dualizing.RelativeCompositionUntwisted`, which carries nothing beyond the
hypotheses on `K_{A/R}`.  It is an isomorphism of `D(C)`, so what it leaves open of the
untwisted half is its *descent to `D(C')`*, for the same reason (★) itself needs one.  **What is
missing besides that descent is the twist by `Y`**, that is the tensor–Hom diagonal

  `Y ⊗ᴸ_C RHom_C(C', X) ⟶ RHom_C(C', Y ⊗ᴸ_C X)`,

and none of the four criteria of [stacks 0ATK],
`DCAG.DerivedTensorHomDiagonal.isIso_derivedTensorHomDiagonal`, applies to it:

* `Y` is not perfect over `C`, nor is `X = K_{A/R} ⊗ᴸ_A C`, nor is `C'`: being a quotient of `C`
  by the ideal generated by the diagonal ideal of `A` over `R`, `C'` has no reason to have finite
  projective dimension;
* `Y` has no lower bound on its Tor amplitude over `C`, which is what the third and fourth
  criteria need.  This is defeated by the single witness already recorded in
  `StacksFrontier.RingTheory.Dualizing.RelativeUniqueness`: take `R = A = k` a field,
  `B = k[x, y]/(x, y)²` and `K_{B/A} = Hom_k(B, k)`, which is a relative dualizing complex for
  `k → B`.  The coprojection `p` is flat, so tensoring `Y = K_{B/A} ⊗ᴸ_B C` with the residue
  field of `C` gives `K_{B/A} ⊗ᴸ_B k`, and `K_{B/A}` has two generators and length three over
  the Artinian local ring `B`, hence is not free, hence has infinite projective dimension and
  `Tor_i^B(K_{B/A}, k) ≠ 0` for every `i`.

So (★) is not a corollary of the library's unconditional invertibility criteria, and adding a
perfection or Tor-dimension hypothesis to [stacks 0E2H] would not be the tag.

## Why the degreewise route through [stacks 0E1U] is not the repair

The obvious repair is the one the source uses wherever [stacks 0A6A] is unavailable: produce by
[stacks 0E1U], `DCAG.RelativelyPerfect.exists_homComplex_representation`, a bounded below
complex `H` of `C`-modules, flat over `R` and finitely presented over `C`, representing
`RHom_C(C', X)` compatibly with derived base change, and read (★) off it degree by degree.  **That
does not work, and the reason is not a gap in the library.**  Reading the twist off `H` degreewise
requires the chain-level tensor product `Y ⊗_C H` to compute `Y ⊗ᴸ_C H`, and neither factor is
`K`-flat over `C`: `H` is bounded *below* with flat terms, and such a complex is not `K`-flat —
[stacks 064K], `CochainComplex.KFlat.kFlat_of_flat`, asks for a bound *above*, and the increasing
filtration of a cochain complex by bounded subcomplexes that would reduce the bounded-below case
to the bounded one runs the wrong way, the degreewise truncations keeping low degrees being
quotients and not subobjects.  The discrepancy is not hypothetical: a tensor factor that is only
bounded with terms flat over a *subring* — which is all that `Y = K_{B/A} ⊗ᴸ_B C` is, its terms
being flat over `A` and not over `C` — is exactly the situation of the witness recorded in the
documentation of
`DCAG.DerivedTensorHomDiagonal.isIso_derivedTensorHomDiagonal_of_relativeKFlat`, where the two
sides of the diagonal have cohomology `k^{(ℕ)}` and `k^ℕ` in every degree.

## The route that does work, and the two transports it needs

What `Y` fails over `C` it passes over `D`, and **that half is now proved**: it is
`Dualizing.isIso_derivedTensorHomDiagonal_diagonal_composite` in
`StacksFrontier.RingTheory.Dualizing.RelativeCompositionTorAmplitude`, which carries nothing beyond
relative perfection of the two given complexes.  Choose by [stacks 0DHV],
`PseudoCoherence.isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation`, a bounded
complex `Q` representing `K_{B/A}` whose terms are flat over `A` and finitely presented over `B`.
The terms of `Q ⊗_B C` are `Q^i ⊗_B (B ⊗[R] B) = Q^i ⊗[R] B`, an external tensor product of two
`A`-flat modules, and such a module is flat over `D = A ⊗[R] A`
(`Dualizing.flat_restrictScalars_diagonalExtendScalars`, the first consumer of
`Dualizing.flat_extTensor`); `Q ⊗_B C` is bounded, so it is then `K`-flat over `D` by
[stacks 064K], and it represents `Y` over `D` because the left coprojection `B → C` is flat
(`Dualizing.exists_kFlat_flat_representative_restrictScalars_diagonalDerivedExtension`).  So `Y`
*does* have Tor amplitude bounded below over `D`
(`Dualizing.torAmplitudeAbove_restrictScalars_diagonalDerivedExtension`, which is [stacks 0BYL]
at that representative), and [stacks 0ATK] (3) does apply to the diagonal taken over `D`,

  `Y ⊗ᴸ_D RHom_D(A, X_D) ⟶ RHom_D(A, Y ⊗ᴸ_D X_D)`,   `X_D = K_{A/R} ⊗ᴸ_A D`,

the internal-Hom source `A` being pseudo-coherent over `D` by `Dualizing.isPseudoCoherent_diagonal`
and the target bounded below because `K_{A/R}` is `R`-perfect
(`Dualizing.exists_isGE_diagonalDerivedExtension_of_relativelyPerfect`).

That the diagonal over `D` computes the right thing is what
`Dualizing.diagonalDerivedExtensionBaseChangeIso` is for: it says `X ≅ X_D ⊗ᴸ_D C`, whence
`Y ⊗ᴸ_C X ≅ Y ⊗ᴸ_C (C ⊗ᴸ_D X_D) ≅ Y_D ⊗ᴸ_D X_D`, so the *internal* diagonal of the single ring
`D` — the only one [stacks 0ATK] provides — has for target exactly `RHom_D(A, (Y ⊗ᴸ_C X)_D)`,
`Y ⊗ᴸ_C X` being `K ⊗ᴸ_B C`.  Its source is `Y_D ⊗ᴸ_D RHom_D(A, X_D) ≅ Y_D ⊗ᴸ_D A`, since
`RHom_D(A, X_D) ≅ A` is the diagonal condition of [stacks 0E2C] for `R → A` at `K_{A/R}`; and
`Y_D ⊗ᴸ_D A ≅ Y ⊗ᴸ_C (C ⊗ᴸ_D A) ≅ Y ⊗ᴸ_C C' ≅ K_{B/A} ⊗ᴸ_B C'` is the right-hand side of (★),
using `C' ≅ A ⊗_D C` — which is `Dualizing.diagonalPushoutEquiv`.  So the mathematics of (★) is
settled; what is missing is formal, and it is two transports:

* **Coextension of scalars along a base change.**  `C' ≅ A ⊗_D C` by
  `Dualizing.diagonalPushoutEquiv`, so `Hom_C(C ⊗_D A, W) = Hom_D(A, W)` as `C'`-modules, the
  `C`-action coming from `W`.  Its *derived* content is already in this library: [stacks 0E1W],
  `DCAG.DerivedHom.ExtensionOfScalars.derivedHomRestrictScalarsNatIso`, gives
  `RHom_D(K, W|_D) ≅ RHom_C(K ⊗ᴸ_D C, W)|_D` for every `K` in `D(D)` and `W` in `D(C)`; at
  `K = A[0]` that is the statement wanted, *read in `D(D)`*.  The first of the two steps this
  left is now done: `Dualizing.diagonalDerivedExtensionSingleIso` is the comparison of complexes
  identifying the derived base change of `A[0]` along `D → C` with `C'[0]`.  What is still left
  is the passage from `D(D)` to `D(C')`, for which restriction along `D → C'` reflects
  isomorphisms (`CategoryTheory.Functor.reflectsIsomorphisms_mapDerivedCategory` at
  `ModuleCat.restrictScalars`) but the `C'`-linear morphism to be inverted has first to exist,
  which is the second transport.
* **A `C'`-linear tensor--Hom diagonal.**  (★) is an isomorphism in `D(C')`, so the morphism it
  inverts is a diagonal `Y ⊗ᴸ_C RHom_C(C', -) ⟶ RHom_C(C', Y ⊗ᴸ_C -)` of functors
  `D(C) ⥤ D(C')`, the source being derived Hom *along a ring map* and not the internal Hom of one
  ring.  [stacks 0ATK] and `DCAG.DerivedHom.derivedTensorHomDiagonal` only provide the
  internal diagonal of a single ring (`DCAG.DerivedHom.DerivedInternalHom.Model.diagonal`,
  built from the coevaluation and composition of one ring's internal-Hom bifunctor), and no such
  natural transformation is constructed anywhere here.  Nor does the fourth criterion
  `DCAG.DerivedTensorHomDiagonal.isIso_derivedTensorHomDiagonal_of_relativeKFlat` substitute
  for it: that asks for the tensor factor to be *extended* from a `K`-flat complex over the
  subring, and `Y = K_{B/A} ⊗ᴸ_B C` is not extended from `D` — its terms `Q^i ⊗[R] B` would have
  to be `C ⊗_D P^i`, which forces `Q^i ≅ B ⊗_A M` for some `A`-module `M`.

  **The source functor itself is the obstruction, and it is a missing bifunctor.**  `Y ⊗ᴸ_C -`
  read on `D(C')` is a derived tensor product over `C` of a *fixed* object of `D(C)` with a
  *varying* object of `D(C')`, valued in `D(C')`; no such bifunctor `D(C) × D(C') ⥤ D(C')`
  exists in this library for a ring map.  What exists is the opposite slot:
  `CochainComplex.DerivedTensor.DerivedTensorChangeOfRings` and its packaging
  `Dualizing.derivedTensorProductOver` tensor a *varying* object of `D(C)` with a *fixed* object
  of `D(C')`, and partial application in the other variable is not available.  Of the two routes
  out of this, the second is the one taken: rewrite the source by associativity as
  `(- ⊗ᴸ_{C'} (Y ⊗ᴸ_C C'))`, that is
  `Dualizing.ProjectionFormula.tensorRightDerived C' ((K_{B/A} ⊗ᴸ_B C') )`.  That route needs no
  new bifunctor, and it turns out to need no transport either: the projection formula
  `Dualizing.ProjectionFormula.derivedProjNatIso` *is* the required comparison, and mating it
  across the adjunction of [stacks 0A70] produces the morphism directly.  It is
  `Dualizing.ProjectionFormula.derivedTensorHomDiagonalAlongRingHom`, with the canonical
  instantiation `derivedTensorHomDiagonalRestrictScalars` and the characterisation
  `homEquiv_derivedProjDiagonalTranspose` that determines it uniquely.  The first route — build
  the missing bifunctor, for which the structure above is the template and
  `DCAG.Cohomology.MixedDerivedTensor.mixedDerivedTensorPullback` (`D(O) × D(O') ⥤ D(f⁻¹O')`,
  the ringed-topos analogue of [stacks 08I6]) the structural precedent — is therefore not needed.

  What remains is *invertibility*, and it is two comparisons rather than one.  The diagonal
  above is a morphism of `D(C')`, and the only handle on it is conservativity of restriction;
  but restricting along `φ` lands over `C`, not over `D`, and
  `Res_{D → C'} = Res_{D → C} ∘ Res_φ`, so going straight to `D(D)` does not avoid the second
  step.  Writing `X = K_{A/R} ⊗ᴸ_A C` and `Y = K_{B/A} ⊗ᴸ_B C`:

  * **Comparison I** — that `Res_φ` of the along-ring-map diagonal is the single-ring diagonal
    of `C` at `(Y, X, C'[0])`.  Transposing both sides through
    `Dualizing.derivedCoextendRestrictScalars_adj`, or equivalently
    `Dualizing.restrictScalarsDerived_adj_derivedHom` ([stacks 0A70]), and using
    `Dualizing.ProjectionFormula.homEquiv_derivedProjDiagonalTranspose` and
    `Dualizing.derivedTensorHomDiagonalOverRing_homEquiv` reduces this to a single equation:
    that the projection formula is compatible with the counit of extension ⊣ restriction and
    with the derived associator.  Comparison I is worth having on its own, as the general
    statement that the diagonal along a ring map, restricted along that map, is the internal
    diagonal at the algebra; it would also give the along-ring-map diagonal its first consumer.

    **What of Comparison I is now proved**, in
    `StacksFrontier.RingTheory.Dualizing.UpperShriek.ProjectionFormulaCounit`: its *counit half*
    and the reduction of the owed equation to chain level.  The counit half is
    `Dualizing.ProjectionFormula.restrict_derivedTensorHomDiagonalAlongRingHom_comp_counit` —
    `Res_φ` of the along-ring-map diagonal, composed with the counit of [stacks 0A70], is the
    projection formula followed by that counit in the first tensor factor — together with
    `Dualizing.ProjectionFormula.eq_derivedTensorHomDiagonalAlongRingHom_iff`, which says that
    equation *characterises* the diagonal along `φ`, so a candidate identification may be
    checked against the projection formula and the counit with the along-ring-map diagonal no
    longer mentioned.  The owed equation itself is now stated,
    `Dualizing.ProjectionFormula.ProjCounitCompat`, and two things are known about it.
    `Dualizing.ProjectionFormula.projCounitCompat_iff` **transposes the lax monoidal structure
    map away**: both `Dualizing.derivedTensorBaseChange` and the derived-Hom base-change
    morphism of [stacks 0E1X] that it is a double transpose of disappear, leaving a closed
    formula for the *inverse* projection formula as a transpose of the counit read backwards
    through [stacks 0E1W].  And `Dualizing.ProjectionFormula.projCounitCompat_of_kFlat`
    **reduces it to representatives**: both sides are natural in both variables
    (`projCounitCompat_of_rep` in the object of `D(C')`, `projCounitCompatAt_of_iso` in the
    object of `D(C)`), so it is enough to prove the equation at the class of a K-flat complex
    and the class of an arbitrary complex — the situation in which the projection formula has a
    value, `Dualizing.ProjectionFormula.derivedProjNatIso_hom_app_Q`, the counit has one,
    `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_counit_app_eq`,
    and the structure map has one through
    `Dualizing.derivedTensorBaseChange_comp_map`.  What remains of `ProjCounitCompat` itself is
    therefore exactly a pasting of chain-level comparisons: it still has to be done at chain
    level, because `Dualizing.ProjectionFormula.derivedProjNatIso` has no adjunction-level or
    monoidal characterisation — it is descended from pasted chain-level comparisons and is
    pinned only by `derivedProjKFlat_hom_app_Q`, `derivedProjNatIso_hom_app_Q` and two
    naturality lemmas — but of *that equation* no further reduction, invertibility criterion or
    choice of representative is needed.  The same is not true of Comparison I as a whole; the
    next paragraph says what Comparison I costs.

    **Comparison I is proved against two named coherences.**  The object it needs is
    a morphism `Res_φ ∘ derivedHom φ ⟶ hom(op C'[0], −)`.  It exists, and is an
    isomorphism, as `Dualizing.ProjectionFormula.restrictCoextendInternalHomIso` in
    `StacksFrontier.RingTheory.Dualizing.UpperShriek.RestrictedCoextension`: both functors are right
    adjoints — the first by [stacks 0GMT] and [stacks 0A70] composed, the second by [stacks 0A63]
    — of left adjoints identified by `Dualizing.ProjectionFormula.restrictExtendIso`, which is the
    projection formula at the tensor unit of `D(C')`.  With it,
    `Dualizing.ProjectionFormula.restrict_derivedTensorHomDiagonalAlongRingHom_eq_diagonal` is
    Comparison I as a commuting square of morphisms of `D(C)`, and
    `Dualizing.ProjectionFormula.isIso_restrict_derivedTensorHomDiagonalAlongRingHom` transports
    the invertibility.  Both take one hypothesis: that the projection formula is linear for
    `Dualizing.ProjectionFormula.restrictedAction`, the action of the algebra on a restricted
    object.  **That hypothesis is not `ProjCounitCompat`**.  The
    derivation is in
    `StacksFrontier.RingTheory.Dualizing.UpperShriek.DiagonalComparisonBridge`: cancelling the
    algebra action off both sides, `restrictedAction_comp_derivedProj_iff`, leaves the
    restricted counit against the projection formula, and
    `restrictedAction_comp_derivedProj_of_projCounitCompatAt` supplies the linearity from
    `ProjCounitCompatAt` **together with** a second coherence,
    `Dualizing.ProjectionFormula.ProjTensorBaseChangeCompat`, in which neither counit nor any
    object of `D(C')` occurs.  The two are not independent:
    `Dualizing.ProjectionFormula.projTensorBaseChangeCompat_iff_canonical` in
    `StacksFrontier.RingTheory.Dualizing.UpperShriek.ProjectionFormulaCanonical` shows that
    granted `ProjCounitCompatAt` at the three pairs the second coherence mentions the
    projection formula at, it becomes
    `Dualizing.ProjectionFormula.CanonicalProjTensorBaseChangeCompat` — an identity in which no
    projection formula occurs at all, built from the unit and counit of [stacks 0GMT], the
    section of the lax monoidal structure map of derived base change, and the symmetric
    monoidal structure of [stacks 0A63].  So the residue of this bullet is `ProjCounitCompat`
    and the associativity of that structure map, which this library nowhere records.
  * **Comparison II** — that `C`-diagonal against the `D`-internal one at
    `(Res_{D → C} Y, X_D, A[0])`, under `Dualizing.diagonalDerivedExtensionBaseChangeIso` and
    `Dualizing.diagonalDerivedExtensionSingleIso` / `Dualizing.diagonalPushoutEquiv`, which is
    where [stacks 0ATK] (3) becomes usable.  Over `C` itself no disjunct of 0ATK applies: the
    witness recorded below kills the Tor-amplitude one, `C'` is not perfect over `C`, and the
    relative-K-flat disjunct needs `Y` extended from `D`, which the witness below also refutes.
    Descending to `D` needs compatibility of [stacks 0E1W] with evaluation, and 0E1W is itself
    pinned only on K-flat/K-injective representatives, so that is a second chain-level
    coherence of the same kind; no lemma anywhere relates 0E1W to a diagonal.

  **Comparisons I and II are the whole of what is owed.**  The invertibility they are there to
  transport is no longer owed: the `D`-internal diagonal at `(Y_D, X_D, A[0])` is an
  isomorphism, unconditionally, by
  `Dualizing.isIso_derivedTensorHomDiagonal_diagonal_composite` in
  `StacksFrontier.RingTheory.Dualizing.RelativeCompositionTorAmplitude`.  So the residue of (★) is
  purely an identification of morphisms — two equations, each between a diagonal already
  constructed in this library and another one already constructed in it — and no further
  invertibility criterion, Tor-amplitude bound or choice of representative is involved.

  The step is not a single comparison with the diagonal over `D`, for the reason given above:
  restriction along `φ` cannot reach `D` in one step.

What this file supplies of that route is the algebra it rests on: `Dualizing.diagonalBaseMap` with
`Dualizing.flat_diagonalBaseMap` and `Dualizing.diagonalQuotient_comp_diagonalBaseMap`, which say
that `D → C` is flat and that `Dualizing.diagonalQuotient` lies over the diagonal `D → A`; the
pushout property itself, `Dualizing.diagonalPushoutEquiv`; and the factorisation of the left
coprojection through the diagonal with its derived consequence,
`Dualizing.diagonalBaseMap_comp_includeLeftRingHom` and
`Dualizing.diagonalDerivedExtensionBaseChangeIso`.  The algebraic step that gives `Y` its
Tor-amplitude bound over `D` — the flatness over `D = A ⊗[R] A` of an external tensor product
`M ⊗[R] N` of two `A`-flat modules, which is what makes the terms of `Q ⊗_B C` flat over `D` — is
`Dualizing.flat_extTensor` in `StacksFrontier.RingTheory.Dualizing.ExternalTensorFlat`, proved there
for two `R`-algebras `S` and `T` and specialised to `S = T = A` by applying it to the two
`A`-module structures explicitly.  It is not an instance of `Dualizing.flat_tensorProduct` below,
whose conclusion is flatness over the base `R` of a tensor product taken over an intermediate
ring; here the two factors are tensored over the base and the flatness is asserted over the
tensor product of the intermediate ring with itself.  Its passage from the terms to the complex
and on to the Tor-amplitude bound is
`StacksFrontier.RingTheory.Dualizing.RelativeCompositionTorAmplitude`.

## What else [stacks 0E2H] needs, and where it is now proved

Clause (1) of [stacks 0E2C] for `K` is **transitivity of relative perfection**: `K_{A/R}` is
`R`-perfect in `D(A)`, `K_{B/A}` is `A`-perfect in `D(B)`, and one wants
`K_{A/R} ⊗ᴸ_A K_{B/A}` to be `R`-perfect in `D(B)`.  The source does not state it: §15.85 has
only [stacks 0DHU] (perfect tensor relatively perfect, over a fixed base) and [stacks 0DHW]
(base change of the base ring), and [stacks 0E2H] never needs it because the identification with
`(ψ ∘ φ)^!(R)` supplies relative perfection for free.  **It is now proved directly**, in
`StacksFrontier.RingTheory.Dualizing.RelativePerfectionTransitivity`, as
`Dualizing.isRelativelyPerfect_derivedTensorProductOver`.

The degreewise content is this file's: `Dualizing.flat_tensorProduct` and
`Dualizing.finitePresentation_tensorProduct` give that for `P` an `A`-module flat over `R` and
finitely presented over `A`, and `Q` a `B`-module flat over `A` and finitely presented over `B`,
the module `Q ⊗[A] P` is flat over `R` and finitely presented over `B`.  [stacks 0DHV] is an
equivalence, so it reduces both hypotheses and the conclusion to bounded models with exactly
those termwise properties; the object `K_{A/R} ⊗ᴸ_A K_{B/A}` is a derived tensor product over `A`
of a varying object of `D(A)` with the fixed object `K_{B/A}` of `D(B)`, so — unlike the source
functor of (★) — it *is* expressible with what the library has, namely
`Dualizing.derivedTensorProductOver (algebraMap A B) K_{B/A}`.

The passage from the terms to the complexes is what the cited file adds.  Note which factor
carries the `K`-flatness: the *fixed* one.  The varying model has terms flat over `R`, not over
`A`, so it is not `K`-flat over `A` and the counit of the derived functor is not invertible at it
for that reason; but the fixed model is bounded with `A`-flat terms, hence `K`-flat over `A` by
[stacks 064K], and so the chain-level tensor-total functor already inverts quasi-isomorphisms —
its underlying complex of `A`-modules is a total tensor product with that `K`-flat complex, and
restriction of scalars reflects quasi-isomorphisms.  A left derived functor of a functor
inverting the weak equivalences has invertible counit, which makes the comparison hold at *every*
complex (`Dualizing.isIso_alphaF_of_kFlat_restrictScalars`).  Boundedness of the total complex is
read off the same underlying complex of `A`-modules.

## References

* [Stacks Project, Tag 0E2H](https://stacks.math.columbia.edu/tag/0E2H)
* [Stacks Project, Tag 0E2C](https://stacks.math.columbia.edu/tag/0E2C)
* [Stacks Project, Tag 0C0F](https://stacks.math.columbia.edu/tag/0C0F)
* [Stacks Project, Tag 0A6A](https://stacks.math.columbia.edu/tag/0A6A)
* [Stacks Project, Tag 0ATK](https://stacks.math.columbia.edu/tag/0ATK)
* [Stacks Project, Tag 0E1U](https://stacks.math.columbia.edu/tag/0E1U)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0DHV](https://stacks.math.columbia.edu/tag/0DHV)
* [Stacks Project, Tag 064K](https://stacks.math.columbia.edu/tag/064K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

noncomputable section

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- The canonical surjection `B ⊗[R] B → B ⊗[A] B`. -/
def diagonalQuotient : (B ⊗[R] B) →ₐ[R] (B ⊗[A] B) :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[A] B)
    ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R)
    fun _ _ => Commute.all _ _

/-- The surjection `B ⊗[R] B → B ⊗[A] B` on a homogeneous tensor. -/
@[simp]
theorem diagonalQuotient_tmul (b₁ b₂ : B) :
    diagonalQuotient R A B (b₁ ⊗ₜ[R] b₂) = b₁ ⊗ₜ[A] b₂ := by
  simp [diagonalQuotient]

end

/-! ### The algebra of the composite diagonal

The two unconditional algebraic ingredients of [stacks 0E2H].  The first is that the map of
diagonals `A ⊗[R] A → B ⊗[R] B` is flat and that `Dualizing.diagonalQuotient` lies over the
diagonal of `R → A`, which is what exhibits `B ⊗[A] B` as a base change of `A` and makes
[stacks 0A6A] (3) available at `A ⊗[R] A → B ⊗[R] B`.  The second is the degreewise content of
transitivity of relative perfection; see the module documentation for both. -/

section CompositeAlgebra

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- The map of diagonals `A ⊗[R] A → B ⊗[R] B` induced by `A → B`. -/
noncomputable def diagonalBaseMap : (A ⊗[R] A) →ₐ[R] (B ⊗[R] B) :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (IsScalarTower.toAlgHom R A B)

/-- The map of diagonals on a homogeneous tensor. -/
@[simp]
theorem diagonalBaseMap_tmul (a a' : A) :
    diagonalBaseMap R A B (a ⊗ₜ[R] a') = algebraMap A B a ⊗ₜ[R] algebraMap A B a' := rfl

/-- **`Dualizing.diagonalQuotient` lies over the diagonal of `R → A`.**  The surjection
`B ⊗[R] B → B ⊗[A] B` precomposed with the map of diagonals `A ⊗[R] A → B ⊗[R] B` is the
multiplication map `A ⊗[R] A → A` followed by `A → B` and the left coprojection of `B ⊗[A] B`.
This is the commuting square expressing `B ⊗[A] B` as a base change of `A` along
`A ⊗[R] A → B ⊗[R] B`. -/
theorem diagonalQuotient_comp_diagonalBaseMap :
    (diagonalQuotient R A B).toRingHom.comp (diagonalBaseMap R A B).toRingHom =
      ((Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B).comp
          (algebraMap A B)).comp
        (Algebra.TensorProduct.lmul' R : A ⊗[R] A →ₐ[R] A).toRingHom := by
  have key (b : B) (a : A) : b ⊗ₜ[A] algebraMap A B a = (b * algebraMap A B a) ⊗ₜ[A] (1 : B) :=
    calc b ⊗ₜ[A] algebraMap A B a = b ⊗ₜ[A] (a • (1 : B)) := by rw [Algebra.smul_def, mul_one]
      _ = (a • b) ⊗ₜ[A] (1 : B) := (TensorProduct.smul_tmul a b 1).symm
      _ = (b * algebraMap A B a) ⊗ₜ[A] (1 : B) := by rw [Algebra.smul_def, mul_comm]
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a a' =>
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        diagonalBaseMap_tmul, diagonalQuotient_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        map_mul, Algebra.TensorProduct.includeLeftRingHom_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      exact key _ _
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end CompositeAlgebra

/-! ### `B ⊗[A] B` as a base change of the diagonal

Writing `C = B ⊗[R] B`, `C' = B ⊗[A] B` and `D = A ⊗[R] A`, the square recorded by
`Dualizing.diagonalQuotient_comp_diagonalBaseMap` is a pushout: `C' ≅ C ⊗[D] A`.  That
identification is what exhibits `Dualizing.diagonalQuotient` as the base change of the diagonal
`D → A` along the flat map `D → C`, and it is the algebraic input of the route described in the
module documentation. -/

section DiagonalPushout

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- `B ⊗[R] B` as an algebra over the diagonal `A ⊗[R] A`, via `Dualizing.diagonalBaseMap`. -/
@[instance_reducible]
noncomputable def diagonalAlgebra : Algebra (A ⊗[R] A) (B ⊗[R] B) :=
  (diagonalBaseMap R A B).toRingHom.toAlgebra

/-- `A` as an algebra over the diagonal `A ⊗[R] A`, via the multiplication map. -/
@[instance_reducible]
noncomputable def diagonalAlgebraSelf : Algebra (A ⊗[R] A) A :=
  (Algebra.TensorProduct.lmul' R : A ⊗[R] A →ₐ[R] A).toRingHom.toAlgebra

/-- `B ⊗[A] B` as an algebra over `B ⊗[R] B`, via `Dualizing.diagonalQuotient`. -/
@[instance_reducible]
noncomputable def diagonalQuotientAlgebra : Algebra (B ⊗[R] B) (B ⊗[A] B) :=
  (diagonalQuotient R A B).toRingHom.toAlgebra

/-- `B ⊗[A] B` as an algebra over the diagonal `A ⊗[R] A`. -/
@[instance_reducible]
noncomputable def diagonalAlgebraQuot : Algebra (A ⊗[R] A) (B ⊗[A] B) :=
  ((diagonalQuotient R A B).toRingHom.comp (diagonalBaseMap R A B).toRingHom).toAlgebra

/-- The scalar tower `A ⊗[R] A → B ⊗[R] B → B ⊗[A] B`. -/
theorem diagonalIsScalarTower :
    letI := diagonalAlgebra R A B
    letI := diagonalQuotientAlgebra R A B
    letI := diagonalAlgebraQuot R A B
    IsScalarTower (A ⊗[R] A) (B ⊗[R] B) (B ⊗[A] B) :=
  let := diagonalAlgebra R A B
  let := diagonalQuotientAlgebra R A B
  let := diagonalAlgebraQuot R A B
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The scalar tower `A ⊗[R] A → A → B ⊗[A] B`: this is exactly
`Dualizing.diagonalQuotient_comp_diagonalBaseMap`. -/
theorem diagonalIsScalarTowerSelf :
    letI := diagonalAlgebraSelf R A
    letI := diagonalAlgebraQuot R A B
    IsScalarTower (A ⊗[R] A) A (B ⊗[A] B) :=
  let := diagonalAlgebraSelf R A
  let := diagonalAlgebraQuot R A B
  IsScalarTower.of_algebraMap_eq fun x =>
    (RingHom.congr_fun (diagonalQuotient_comp_diagonalBaseMap R A B) x)

end DiagonalPushout

/-! ### The derived base change of the diagonal of `R → A` along `A ⊗[R] A → B ⊗[R] B`

The left coprojection `A → B ⊗[R] B` factors through the diagonal `A ⊗[R] A`
(`Dualizing.diagonalBaseMap_comp_includeLeftRingHom`), so the derived base change of `K_{A/R}` to
`C = B ⊗[R] B` is the derived base change along `D → C` of its derived base change to
`D = A ⊗[R] A`.  This is what exhibits the untwisted tensor factor `X = K_{A/R} ⊗ᴸ_A C` of the
module documentation as extended from `D`. -/

section DiagonalBaseChange

noncomputable section

end

end DiagonalBaseChange

/-! ### Derived base change along a flat ring map, on a module in degree zero

The first of the two transports the module documentation asks for: the derived base change of the
diagonal `A` along the flat map `D → C` is `C'`.  Flatness makes termwise extension of scalars
exact, so the comparison of `Dualizing.totalDerivedExtensionScalarsIsoOfFlat` is an isomorphism and
derived extension of scalars commutes with the degree-zero single-object functor; the module-level
identification `C ⊗[D] A ≅ C'` is `Dualizing.diagonalPushoutEquiv`. -/

section FlatSingle

variable {R A : Type u} [CommRing R] [CommRing A]

/-- Extension of scalars along a flat ring map is exact. -/
theorem preservesFiniteLimits_extendScalars_of_flat (f : R →+* A) (hf : f.Flat) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f) ∧
      PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} f) := by
  let := f.toAlgebra
  have : Module.Flat R A := hf
  refine ((Functor.exact_tfae (ModuleCat.extendScalars.{u, u, u} f)).out 2 4).mp ?_
  intro T hT
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
  exact Module.Flat.lTensor_exact A hT

/-- **Derived extension of scalars along a flat ring map is the degreewise one.** -/
noncomputable def totalDerivedExtensionScalarsIsoOfFlat (f : R →+* A) (hf : f.Flat) :
    letI := (preservesFiniteLimits_extendScalars_of_flat f hf).1
    letI := (preservesFiniteLimits_extendScalars_of_flat f hf).2
    (totalDerivedExtensionScalars.{u, u, u} f).functor ≅
      (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategory := by
  let := (preservesFiniteLimits_extendScalars_of_flat f hf).1
  let := (preservesFiniteLimits_extendScalars_of_flat f hf).2
  let F := ModuleCat.extendScalars.{u, u, u} f
  let D := totalDerivedExtensionScalars.{u, u, u} f
  have : F.PreservesHomology :=
    CochainComplex.DerivedTensor.extensionScalars_preservesHomology f hf
  have : IsIso D.comparison := Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    D.functor D.comparison (W := HomologicalComplex.quasiIso
      (ModuleCat.{u} R) (ComplexShape.up ℤ)) (by
      intro X Y g hg
      have : QuasiIso g := hg
      change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex _).map g))
      infer_instance)
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ D.functor) (DerivedCategory.Q ⋙ F.mapDerivedCategory) _ _
    (asIso D.comparison ≪≫ F.mapDerivedCategoryFactors.symm)

/-- **Derived extension of scalars along a flat ring map, on a module in degree zero.** -/
noncomputable def totalDerivedExtensionScalarsSingleIsoOfFlat (f : R →+* A) (hf : f.Flat)
    (M : ModuleCat.{u} R) :
    (totalDerivedExtensionScalars.{u, u, u} f).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        ((ModuleCat.extendScalars.{u, u, u} f).obj M) :=
  let := (preservesFiniteLimits_extendScalars_of_flat f hf).1
  let := (preservesFiniteLimits_extendScalars_of_flat f hf).2
  (totalDerivedExtensionScalarsIsoOfFlat f hf).app _ ≪≫
    ((ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategorySingleFunctor 0).app M

end FlatSingle

end Dualizing

end
