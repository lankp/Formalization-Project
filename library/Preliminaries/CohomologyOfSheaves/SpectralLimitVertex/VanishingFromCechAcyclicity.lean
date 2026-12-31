/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SpectralLimitVertex/VanishingFromCechAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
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
public import Mathlib.Topology.Category.Profinite.Product
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveAbelianSheaves
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasisForAbelianSheaves
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.CohomologyOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.ModuleCohomologyDeltaFunctor
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.Locality.AbelianCohomologySheafOnSections
public import Preliminaries.SheavesOnSpaces.Limits.DescendOpens
public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import Preliminaries.Topology.Spectral.ConstructibleProfinite

/-!
# Vanishing of cohomology for Čech-acyclic abelian sheaves

## Main results

* `DCAG.Cohomology.AbelianBasis.isZero_H'_of_cechAcyclic`: let `X` have a basis of quasi-compact
  opens closed under intersection. An abelian sheaf with vanishing Čech cohomology in positive
  degrees for the finite covers by quasi-compact opens has vanishing cohomology in positive degrees
  over every quasi-compact open.

## References

* [Stacks Project, Tag 0069](https://stacks.math.columbia.edu/tag/0069)
* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
* [Stacks Project, Tag 0A37](https://stacks.math.columbia.edu/tag/0A37)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.Cohomology.Basis (OpenCover compactOpens)
open DCAG.Cohomology.Vanishing (compactCovers isBasis_compactOpens
  compactCovers_mem_compactOpens exists_compactCover_refines)
open DCAG.Cohomology.AbelianColimit (abSections nonempty_H'functor_iso_rightDerived)

universe u

namespace DCAG.Cohomology.AbelianBasis

variable {X : Type u} [TopologicalSpace X]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-! ### Čech-acyclic abelian sheaves -/

/-- Let `X` have a basis of quasi-compact opens whose binary intersections are quasi-compact, and
let `F` be an abelian sheaf whose Čech cohomology vanishes in positive degrees for every finite
cover of a quasi-compact open by quasi-compact opens. Then `Hⁿ(U, F) = 0` for every quasi-compact
open `U` and every `n > 0`. -/
theorem isZero_H'_of_cechAcyclic (hBasis : PrespectralSpace X)
    (hInter : QuasiSeparatedSpace X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hCech : ∀ W ∈ compactCovers X, ∀ n : ℕ, 0 < n →
      IsZero (((cechComplexFunctor W.obj).obj F.obj).homology n))
    (U : Opens X) (hU : IsCompact (U : Set X)) (n : ℕ) (hn : 0 < n) :
    IsZero (Sheaf.H'.{u, u, u} F n U) :=
  cechToCohomologyOnBasis F (compactOpens X) isBasis_compactOpens (compactCovers X)
    compactCovers_mem_compactOpens (fun V hV ↦ exists_compactCover_refines V hV) hCech U hU n hn

end DCAG.Cohomology.AbelianBasis

end
