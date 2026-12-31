/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/CohomologyDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Sites.EpiMono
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
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.CohomologyOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.ModuleCohomologyDeltaFunctor
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.CohomologyOfSchemes.TopDegreeBaseChange.CoproductsFromFiltered

/-!
# Cohomology over a compact open and direct sums

Let `X` be a ringed space with a basis of compact opens whose intersections are compact.  The
cohomology of modules over a compact open commutes with filtered colimits and with direct sums.

## Main results

* `preservesColimitsOfShape_Hfunctor_of_isFiltered`: the statement for filtered colimits.
* `preservesColimitsOfShape_discrete_Hfunctor`: the statement for direct sums.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01FF
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace DCAG.Cohomology.DirectSum

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} R)]

/-- The functor `H^q(U, -)` is additive. -/
theorem additive_Hfunctor (U : Opens X) (q : ℕ) : (Hfunctor R U q).Additive :=
  (ModuleDelta.cohomologyDeltaFunctor R U).additive q

attribute [local instance] additive_Hfunctor

/-- The cohomology of modules over a compact open commutes with filtered colimits. -/
theorem preservesColimitsOfShape_Hfunctor_of_isFiltered
    (hBasis : PrespectralSpace X) (hInter : QuasiSeparatedSpace X)
    (U : Opens X) (hU : IsCompact (U : Set X)) (q : ℕ)
    (I : Type u) [SmallCategory I] [IsFiltered I] :
    PreservesColimitsOfShape I (Hfunctor R U q) :=
  ⟨fun {F} ↦
    have : IsIso (colimit.post F (Hfunctor R U q)) :=
      Vanishing.isIso_colimit_post_Hfunctor_of_isCompact R F U hU q
    preservesColimit_of_isIso_post (F := F) (G := Hfunctor R U q)⟩

/-- The cohomology of modules over a compact open commutes with direct sums. -/
theorem preservesColimitsOfShape_discrete_Hfunctor
    (hBasis : PrespectralSpace X) (hInter : QuasiSeparatedSpace X)
    (U : Opens X) (hU : IsCompact (U : Set X)) (q : ℕ) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (Hfunctor R U q) :=
  have : PreservesColimitsOfShape (Finset (Discrete J)) (Hfunctor R U q) :=
    preservesColimitsOfShape_Hfunctor_of_isFiltered R hBasis hInter U hU q _
  CoproductsFromFiltered.preservesColimitsOfShape_discrete (Hfunctor R U q)

end DCAG.Cohomology.DirectSum
