/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/InverseLimitOfAcyclicTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Order.Int.ConditionallyCompleteOrder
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
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.Hypercoverings.Sites.CechNerveHomology
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.SimplicialMethods.CechNerve
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Quotient
public import Preliminaries.SimplicialMethods.SimplicialObject.Copower
public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Sites.Pretopology
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorShortExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally

/-!
# Inverse limits of an acyclic tower of modules on a ringed site

Let `(Fₙ)` be a countable inverse system of modules on a ringed site `(C, O)` and let `B` be a
class of objects such that every object of `C` has a covering by members of `B`. If each `Fₙ` is
acyclic on every member of `B` and the first derived inverse limit of the sections over each
member of `B` vanishes, then the ordinary inverse limit `lim Fₙ` represents the derived inverse
limit `R lim Fₙ`, and `lim Fₙ` is itself acyclic on every member of `B`.

## Main definitions

* `DCAG.Cohomology.SiteInverseLimits.sectionsFunctor` takes the sections of a module over an
  object of the site as an abelian group.

## Implementation notes

The covering class `B` is an `ObjectProperty` of the underlying category and the condition that
every object has a covering by its members is `GrothendieckTopology.HasEnoughObjects`. Cohomology
`H^p(U, F)` is the right derived functor of the abelian-group-valued sections functor over `U`.
For a countable inverse system of abelian groups, `R¹ lim` is the cokernel
of the difference map `1 - shift` on the product, which is `Rlim.firstDerivedLimit`. The first
conclusion is expressed by saying that the ordinary limit, placed in degree zero, satisfies the
defining `IsDerivedLimit` distinguished-triangle predicate, with the existence of the product in
the derived category part of the assertion rather than a hypothesis. The two independent
conclusions of the source are separate declarations.

The site objects, site morphisms, structure rings and modules carry independent universes.
Sheafification of abelian-group-valued presheaves in the module universe, and Grothendieck
abelianness of the modules, are instance arguments as in the surrounding development; at
`RingedSite.{u, u, u}` with modules in `u` both are supplied by Mathlib, so nothing is added to
the hypotheses of the source.

Several steps compare a cochain complex indexed by `ℕ` with its extension by zero to `ℤ`, where
the identification of degree-zero objects is definitional but not available at the transparency
level `rw` and `simp` work at. Those steps state the needed cancellation as a small lemma about
abstract isomorphisms and close the goal with `exact`, whose definitional check runs at default
transparency; `invHomCancel₁` through `comp_map_id` exist for that purpose only.

## References

* [Stacks Project, Tag 0BKY](https://stacks.math.columbia.edu/tag/0BKY)
* [Stacks Project, Tag 0BKS](https://stacks.math.columbia.edu/tag/0BKS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite

universe u v w z g

namespace DCAG.Cohomology.SiteInverseLimits

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, v, w})

section Instances

variable [HasSheafify X.J AddCommGrpCat.{z}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{z}]
  [IsGrothendieckAbelian.{g} (SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

/-- Sheaves of modules on a ringed site have enough injectives, being Grothendieck abelian. -/
local instance modulesEnoughInjectives :
    EnoughInjectives (SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  IsGrothendieckAbelian.enoughInjectives.{g}

end Instances

/-- The sections over an object of a ringed site, as a functor from modules to abelian groups. -/
abbrev sectionsFunctor (U : X.C) :
    SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤ AddCommGrpCat.{z} :=
  SheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (op U) ⋙
    forget₂ (ModuleCat.{z, w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U)))
      AddCommGrpCat.{z}

private instance evaluation_additive (U : X.C) :
    (SheafOfModules.evaluation.{z} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (op U)).Additive :=
  DCAG.SheafOfModules.evaluationAdditive.{z}
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (op U)

private instance evaluation_preservesFiniteLimits (U : X.C) :
    PreservesFiniteLimits
      (SheafOfModules.evaluation.{z} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (op U)) :=
  SheafOfModules.Finite.evaluationPreservesFiniteLimits
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (op U)

private instance evaluation_preservesLimitsOfShape_discrete (U : X.C) :
    PreservesLimitsOfShape (Discrete ℕ)
      (SheafOfModules.evaluation.{z} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (op U)) :=
  SheafOfModules.evaluationPreservesLimitsOfShape.{z}
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (D := Discrete ℕ) (op U)

/-! The generic inverse-limit material -- the product of injective resolutions, the product and
K-injective preservation lemmas, and the three-term inverse-limit sequence -- lives in
`Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers`, which this file already
imports.  None of it mentions a site or a space. -/

/-! ### The right derived functor helpers used below

`CategoryTheory.rightDerivedPlusObjIso`, `CategoryTheory.rightAcyclic_iff_isZero_rightDerived`
and `CategoryTheory.isZero_rightDerived_kernel` are stated once, in
`Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers`, which this file imports. -/

end DCAG.Cohomology.SiteInverseLimits

end
