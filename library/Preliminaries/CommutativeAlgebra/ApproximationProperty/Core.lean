/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/ApproximationProperty/Core.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Data.Set.Card
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.Criteria
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Jacobson.Ideal
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.HenselianRetraction
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Topology.Connected.Basic
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import Mathlib.CategoryTheory.WithTerminal.Lemmas
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Tactic.DeriveFintype
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity

/-!
# The core of Rotthaus' theorem

Let `B` be a Noetherian local domain with the approximation property and `B^∧` its completion.
This file proves that for every prime `P` of `B^∧` with `P ∩ B = 0` the local ring `B^∧_P` is
regular (Rotthaus, Claim (3.2)), given a presentation `ρ : R ↠ B^∧` by a complete regular local
ring `R` which is a filtered colimit of smooth algebras over a ring `R₀` mapping compatibly to `B`
and containing elements whose images generate an ideal primary to the maximal ideal of `R` (such
a presentation exists by the Cohen structure theorem and Popescu's theorem).

The proof is Rotthaus' (Sections 2 and 3). Suppose the claim fails. The singular locus of the
complete local ring `B^∧` is closed (complete local rings are J-2), so it is the zero locus of an
ideal, with finitely many minimal primes. Choose a singular prime `𝔭` with `𝔭 ∩ B = 0` of maximal
coheight `k_v`, and `c ∈ B ∖ 0` lying in every minimal singular prime of larger coheight (these
meet `B`). Encode `𝔭` by a solution in `R` of the certificate system over `R₀`, approximate this
solution by solutions whose values lie in `B` modulo `ker ρ` (the approximation property, through
the ind-smoothness of `R` over `R₀`), and read off from each approximation a minimal singular
prime of coheight `k_v` meeting `B`. Infinitely many approximations give the same prime `𝔓'`,
and Krull's intersection theorem gives `𝔭 ⊆ 𝔓'`, hence `𝔭 = 𝔓'`, a contradiction.

## Implementation notes

The argument departs from Rotthaus' text in the following points, none of which changes the
statement.

* Instead of her equations (2.1), which force the approximated generators of `𝔮 = ker ρ` to
  generate `𝔮`, the approximations are taken congruent to the true solution modulo
  `𝔮 ∩ 𝔪_R ^ n` (a lift along the henselian pair `(R, 𝔮 ∩ 𝔪_R ^ n)`); Artin–Rees and Nakayama then
  show that they generate `𝔮`.
* The prime is an associated prime of the ideal of the `V`'s containing the annihilator of `S`,
  instead of a primary component, and unmixedness in the Cohen–Macaulay ring `R` gives its
  coheight.
* The singularity relations are indexed by the sets of `ht 𝔮` generators of `𝔮` rather than by
  permutations, and a prime of maximal coheight replaces one of minimal height.
* Her Theorem 2 (a power series ring over an excellent discrete valuation ring is a filtered
  colimit of smooth algebras) is replaced by Popescu's theorem applied to `ℤ[X] → Λ[[X]]`.

## References

* [C. Rotthaus, *Rings with approximation property*, Math. Ann. 287 (1990), 455–466][Rotthaus]
* [Stacks Project, Tag 07PJ](https://stacks.math.columbia.edu/tag/07PJ)
-/

@[expose] public section

open IsLocalRing

universe u

namespace DCAG.ApproximationProperty

/-- The local ring of a commutative ring at the prime `⊥` (when it is prime) is regular: it is a
field. -/
theorem isRegularLocalRing_localization_of_eq_bot {A : Type u} [CommRing A] (P : Ideal A)
    [P.IsPrime] (hP : P = ⊥) : IsRegularLocalRing (Localization.AtPrime P) := by
  have hmax : maximalIdeal (Localization.AtPrime P) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact (congrArg (Ideal.map _) hP).trans Ideal.map_bot
  have hfield : IsField (Localization.AtPrime P) := (isField_iff_maximalIdeal_eq).2 hmax
  let := hfield.toField
  infer_instance

end DCAG.ApproximationProperty

end
