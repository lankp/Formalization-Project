/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Torsors/GeneratorsOfARankOneModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Sets.Opens
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.Injectives.Sheaf.AbelianSheavesOnSpace
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.RingTheory.LocalRing.Defs

/-!
# The torsor of generators of a rank-one module

For a ringed space `X` and a sheaf of `O_X`-modules `L` which is finite locally free of
rank one, the sections of `L` that trivialize it form a sheaf of sets on which the sheaf
of units of `O_X` acts simply transitively: a torsor under `O_X^*`.  This is the
construction underlying the first half of Stacks Tag 09NU.

## Main definitions

* `unitsAddCommGrpFunctor` sends a commutative ring to its group of units, written
  additively.

## Implementation notes

The units sheaf is obtained by composing the structure sheaf with limit-preserving
functors.  Its sections over `U` are therefore definitionally `Additive O_X(U)ˣ`, and
`Multiplicative.ofAdd (Additive.ofMul f)` is the corresponding section of the
multiplicative group used by the torsor interface of Tag 02FO.

A section generates on `U` precisely when multiplication by its restriction induces a
bijection `O_X(V) → L(V)` for every open `V ≤ U`; this expresses that `O_U → L|_U` is an
isomorphism.  Locality of that condition is `scalar_smul_bijective_of_locally`, which
glues the inverse section by section through the sheaf axiom for `L`.

**The rank-one hypothesis is taken as a hypothesis, not derived.**  Tag 09NU's own
statement hypothesizes only that `L` is invertible
(`DCAG.SheafOfModules.IsInvertible`) and that every stalk of `O_X` is a local ring;
deducing `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L 1` from those two
is exactly clause 2 of Tag 0B8M.  The declarations here that need a local trivialization —
from `exists_local_unit_iso` onwards — carry `IsFiniteLocallyFreeOfRank L 1` as an instance
hypothesis instead, which is the weaker-to-use spelling, and **no declaration in this file
carries a Tag 09NU attribute**.  The restatement at the tag's own hypothesis is
`DCAG.Cohomology.Generators.generatorTorsorOfInvertible` of
`StacksFrontier/Topology/Sheaves/Cohomology/Torsors/GeneratorTorsorOfAnInvertibleModule.lean`,
which consumes clause 2 of Tag 0B8M through
`DCAG.InvertibleRankOneIff.isInvertible_iff_isFiniteLocallyFreeOfRank_one`.

## References

* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
* [Stacks Project, Tag 02FQ](https://stacks.math.columbia.edu/tag/02FQ)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.Generators

/-- The functor sending a commutative ring to its multiplicative group of units,
regarded as an additive commutative group. -/
public abbrev unitsAddCommGrpFunctor :
    Functor CommRingCat.{u} AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

end DCAG.Cohomology.Generators

end
