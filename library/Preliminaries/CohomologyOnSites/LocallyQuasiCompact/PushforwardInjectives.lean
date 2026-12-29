/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/LocallyQuasiCompact/PushforwardInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOnSites.HigherDirectImage.AbelianHigherDirectImageSheafification
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Logic.Small.Set
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Coverage
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Pretopology
public import Mathlib.Topology.Compactness.LocallyCompact
public import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Sheaves.Functors
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Subobject.Basic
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
public import Mathlib.Topology.Maps.Proper.UniversallyClosed
public import Mathlib.Topology.SeparatedMap
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SitesAndSheaves.Cocontinuous.AlmostCocontinuousDefs
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# The direct image of abelian sheaves preserves injectives, in any coefficient universe

For a continuous map `g : X ⟶ Y` of topological spaces in `TopCat.{s}` the direct image `g_*` of
sheaves of abelian groups in `AddCommGrpCat.{t}` preserves injective objects whenever
`UnivLE.{s, t}`, because its left adjoint `g^{-1}` is exact. This is applied to the direct image
of the derived apparatus of [Stacks, Tag 0DCU], at the coefficient universe `max (u + 1) v`.

## Main results

All in the namespace `DCAG.Topology`.

* `preservesFiniteLimits_opensMapOpLan`: the left Kan extension along `(Opens.map g).op` of
  presheaves of abelian groups in any dominating universe is left exact.
* `preservesFiniteLimits_sheafPullbackOpensMap`: hence `g^{-1}` is left exact.

In the namespace `DCAG.Topology.LocallyQuasiCompactZariskiSituation`:

## Implementation notes

`DCAG.Cohomology.Leray.pushforward_preservesInjectiveObjects` and
`DCAG.Cohomology.SpectralLimit.preservesInjectiveObjects_sheafPushforward` fix the coefficient
universe to that of the spaces, because `CategoryTheory.lan_preservesFiniteLimits_of_flat` does;
the proofs here use the general-universe `DCAG.Topology.lan_preservesFiniteLimits_of_flat`
instead. For the same reason `Functor.sheafPullbackConstruction.preservesFiniteLimits` is used
rather than the `Functor.SmallCategories` instance of the same name, which does not apply here.

The two `HasSheafify` instances of `preservesInjectiveObjects_topologicalPushforward` are
transported by `inferInstanceAs`: the topologies `Opens.grothendieckTopology X.obj` and
`Opens.grothendieckTopology ((S.qcSite.inclusion ⋙ locallyQuasiCompactHausdorffToTop).obj X)`
are definitionally but not syntactically equal, so instance search does not cross between them.

## References

* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
* [Stacks Project, Tag 0A37](https://stacks.math.columbia.edu/tag/0A37)
* [Stacks Project, Tag 0DCU](https://stacks.math.columbia.edu/tag/0DCU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace DCAG.Topology

universe t s

variable {X Y : TopCat.{s}} (g : X ⟶ Y) [UnivLE.{s, t}]
  [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{t}]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{t}]

omit [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{t}]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{t}] in
/-- Under `UnivLE.{s, t}`, the left Kan extension along `(Opens.map g).op` of presheaves of
abelian groups in `AddCommGrpCat.{t}` preserves finite limits. -/
theorem preservesFiniteLimits_opensMapOpLan :
    PreservesFiniteLimits ((Opens.map g).op.lan :
      ((Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{t}) ⥤ ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{t})) := by
  have : PreservesFilteredColimitsOfSize.{s, s} (forget AddCommGrpCat.{t}) :=
    preservesFilteredColimitsOfSize_of_univLE.{t, t, s, s} _
  refine DCAG.Topology.lan_preservesFiniteLimits_of_flat (Opens.map g) (fun Z => ?_)
  have : IsFiltered (CostructuredArrow (Opens.map g).op Z) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence (Opens.map g) (Opposite.unop Z))
  infer_instance

/-- Under `UnivLE.{s, t}`, the inverse image along `g` of sheaves of abelian groups in
`AddCommGrpCat.{t}` preserves finite limits. -/
theorem preservesFiniteLimits_sheafPullbackOpensMap :
    PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{t}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)) :=
  have := preservesFiniteLimits_opensMapOpLan.{t} g
  Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

end DCAG.Topology

end
