/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/FibreEulerCharacteristic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.ElementarySplitting
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.TrivialSummands
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.HomEquations
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.PrincipalNeighbourhood
public import Preliminaries.MoreOnAlgebra.Perfect.FiniteComplexEulerCharacteristic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Submodule
import Preliminaries.MoreOnAlgebra.ExtendScalars.Localization
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.RingTheory.Nilpotent.Lemmas
import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
import Preliminaries.MoreOnAlgebra.KFlat.Flat
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.EpiResData
import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Ring.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Euler characteristic of the derived fibres of a bounded complex of projectives

Let `R` be a commutative ring and `P` a bounded complex of finite projective `R`-modules. At a
prime `p` of `R` the alternating sum `∑ (-1)^i dim_{κ(p)} Hⁱ(P ⊗ᴸ_R κ(p))` of the derived-fibre
Betti numbers of `P` is the alternating sum `∑ (-1)^i rank_p(P^i)` of the ranks of its terms, and
so it is a locally constant function on `PrimeSpectrum R`.

## Implementation notes

The derived fibre of a bounded above complex of projectives is computed by termwise extension of
scalars (`comparison_isIso_of_projective`), whose terms are the vector spaces `κ(p) ⊗_R P^i` of
dimension `rank_p(P^i)` (`Module.rankAtStalk_baseChange`). The Euler characteristic of a bounded
complex of finite-dimensional vector spaces is that of its terms,
`DCAG.Perfect.homologyEulerChar_eq_eulerChar`. The ranks of a finite projective module are
locally constant, `Module.isLocallyConstant_rankAtStalk`, and only finitely many terms are
nonzero.

The sums are `finsum`s over `ℤ` with the signs `Int.negOnePow`, the spelling of
`AlgebraicGeometry.DerivedFibreBetti.chiDerivedFibre`.

## References

* [Stacks Project, Tag 0BDJ](https://stacks.math.columbia.edu/tag/0BDJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars TensorProduct

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

variable {R : Type u} [CommRing R]

/-- A complex concentrated in degrees `[a, b]` is zero outside `[a, b]`. -/
theorem isZero_X_of_notMem_Icc (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] {i : ℤ} (hi : i ∉ Set.Icc a b) : IsZero (P.X i) := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with h | h
  · exact P.isZero_of_isStrictlyGE a i h
  · exact P.isZero_of_isStrictlyLE b i h

end DCAG.Perfect

end
