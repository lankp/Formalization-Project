/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/StalkOverOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.RankLocalGenerators
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Regular.RegularSequence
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
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.GroupTheory.GroupAction.Ring
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.MaximalCohenMacaulay
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Preliminaries.SheavesOfModules.StalkFreeBridge.Comparison
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite

/-!
# Finite local freeness over an open, read at a point of that open

A module on a scheme which is finite locally free over an open `V`, in the slice-site spelling
of [Stacks, Tag 01C6], has a free stalk of finite rank at every point of `V`, and is of finite
presentation on a neighbourhood of that point. This is what the conclusion of [Stacks, Tag 0811]
is consumed as in the flattening theorem [Stacks, Tag 0815].

The trivialising covering family of `M.over V` lives on the slice site over `V`; one of its
members has an underlying open containing the given point
(`AlgebraicGeometry.Scheme.Modules.exists_mem_left_of_coversTop`), and over that member the
module is isomorphic to a free module on a finite index type. Descending that trivialisation
from the iterated slice to the slice over the open itself
(`AlgebraicGeometry.Scheme.Modules.freeIsoOverLeft`) gives generating sections of `M` over an
open neighbourhood of the point whose structure map is invertible, which is the input of both
conclusions: `DCAG.StalkFreeBridge.nonempty_stalkLinearEquiv` identifies the stalk with the
finitely supported functions on the index type, and `DCAG.Modules.restrictIsoFree` turns the
same trivialisation into one of the restriction, whence of the pullback.

## Main results

* `AlgebraicGeometry.free_stalk_finitePresentation_of_generatingSections`: the same conclusion
  from a finite free presentation over one open, which is what the pointwise form of the
  conclusion of [Stacks, Tag 0811] supplies directly.

## References

* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **From a finite free presentation on an open to the stalk and a neighbourhood.** If a module
has generating sections over an open `W`, indexed by a finite type and with invertible structure
map, then at every point of `W` its stalk is finite free over the local ring, and it is of finite
presentation on a neighbourhood. -/
theorem free_stalk_finitePresentation_of_generatingSections {X : Scheme.{u}} (M : X.Modules)
    (W : X.Opens) (σ : (M.over W).GeneratingSections) (hσ : IsIso σ.π) (hIfin : Finite σ.I)
    (z : X) (hz : z ∈ W) :
    Module.Free (X.presheaf.stalk z) (M.presheaf.stalk z) ∧
      Module.Finite (X.presheaf.stalk z) (M.presheaf.stalk z) ∧
      ∃ V₂ : X.Opens, z ∈ V₂ ∧
        ((Scheme.Modules.pullback V₂.ι).obj M).IsFinitePresentation := by
  obtain ⟨e⟩ := DCAG.StalkFreeBridge.nonempty_stalkLinearEquiv W M σ hz
  let b : Module.Basis σ.I (X.presheaf.stalk z) (M.presheaf.stalk z) := Module.Basis.ofRepr e
  refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b, W, hz, ?_⟩
  exact (SheafOfModules.isFinitePresentation W.toScheme.ringCatSheaf).prop_of_iso
    ((DCAG.Modules.restrictIsoFree W M σ.I (asIso σ.π)).symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback W.ι).app M)
    (DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_free_of_finite W.toScheme σ.I)

end AlgebraicGeometry

end
