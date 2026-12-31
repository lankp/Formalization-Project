/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/FlasqueReductionOfTheCupProductSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.MapBifunctorHomotopyEquiv
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Additive
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts
public import Preliminaries.SimplicialMethods.SimplicialObject.Homotopy.Cosimplicial
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicTopology.DoldKan.PInfty
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Quotient
public import Preliminaries.SimplicialMethods.SimplicialObject.Copower
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
public import Preliminaries.SheavesOnSpaces.Functors.Pullback.SectionsAndStalks
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Stalks
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections

/-!
# The flasque reduction of the cup-product diagram, and the agreement of its two targets

Let `(S, 𝒪_S)` be a ringed space, put `A = Γ(S, 𝒪_S)`, and let `𝒦^•` and `ℳ^•` be bounded below
complexes of `𝒪_S`-modules. This file proves the first paragraph of the proof of
[Stacks, Tag 0FKV]: there are quasi-isomorphisms `a : 𝒦^• ⟶ 𝒦_1^•` and `b : ℳ^• ⟶ ℳ_1^•` as in
[Stacks, Tag 0FKT] onto bounded below complexes of *flasque* modules for which
`Tot(𝒦^• ⊗_{𝒪_S} ℳ^•) ⟶ Tot(𝒦_1^• ⊗_{𝒪_S} ℳ_1^•)` is a quasi-isomorphism, so that the two diagrams
of [Stacks, Tag 0FKV] -- the one for `(𝒦^•, ℳ^•)` and the one for `(𝒦_1^•, ℳ_1^•)` -- have the same
target `RΓ(S, Tot(𝒦^• ⊗_{𝒪_S} ℳ^•))` in `D(A)`.

## Implementation notes

Every statement about stalks is written in the `stalkComplex` spelling that
`stalkTensorComplexIso` declares, through the abbreviation `stalkComplexMap` for the stalk of a
morphism.  The `.obj`/`.map` spelling of the same thing is definitionally equal but *not*
interchangeable: `HomologicalComplex.mapBifunctorMap` carries `HasMapBifunctor` instance
arguments, and synthesis at the two spellings returns two different instance terms, so an
instance keyed on one is not found for the other even though the two morphisms are defeq.
`DCAG.SheafOfModules.KFlatStalkCriterion` makes the same observation about the two spellings
of the ring sheaf of a ringed space, which is also why the `local instance_reducible` block is
needed to synthesize `DCAG.SheafOfModules.Tensor.sheafTensor S.sheaf`'s instances for
`S : AlgebraicGeometry.RingedSpace`.

## References

* [Stacks Project, Tag 0FKV](https://stacks.math.columbia.edu/tag/0FKV)
* [Stacks Project, Tag 0FKT](https://stacks.math.columbia.edu/tag/0FKT)
* [Stacks Project, Tag 064I](https://stacks.math.columbia.edu/tag/064I)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 08TL](https://stacks.math.columbia.edu/tag/08TL)
-/

@[expose] public section

attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory

universe u

noncomputable section

namespace DCAG.Cohomology.FlasqueReduction

open AlgebraicGeometry AlgebraicGeometry.SheafOfModules
open DCAG.SheafOfModules.KFlatStalkCriterion

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X)

/-- The stalk functor at `x` on `𝒪_X`-modules is additive. -/
local instance :
    (stalkFunctor (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).Additive :=
  stalkFunctor_additive (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x

/-- For the Grothendieck topology of open covers of `X`, the weak equivalences of presheaves of
abelian groups are the locally bijective morphisms. -/
local instance :
    (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance

/-- The stalk at `x` of a morphism of cochain complexes of `𝒪_X`-modules, with its type
written in the `AlgebraicGeometry.SheafOfModules.stalkComplex` spelling that
`DCAG.SheafOfModules.KFlatStalkCriterion.stalkTensorComplexIso` is stated in. -/
def stalkComplexMap {K K' : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) ℤ}
    (a : K ⟶ K') : stalkComplex R x K ⟶ stalkComplex R x K' :=
  ((stalkFunctor (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapHomologicalComplex
    (ComplexShape.up ℤ)).map a

/-- **The stalk-of-a-total-tensor-complex comparison is natural in both complexes.**  For
`a : K ⟶ K'` and `b : L ⟶ L'`, the stalk at `x` of the induced map
`Tot(K ⊗_{𝒪_X} L) ⟶ Tot(K' ⊗_{𝒪_X} L')` is, through
`DCAG.SheafOfModules.KFlatStalkCriterion.stalkTensorComplexIso`, the map induced on total
tensor complexes of stalks by the two stalk maps. -/
theorem stalkTensorComplexIso_hom_naturality
    {K K' L L' : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) ℤ}
    (a : K ⟶ K') (b : L ⟶ L') :
    ((stalkFunctor (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
        (HomologicalComplex.mapBifunctorMap a b
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R) (ComplexShape.up ℤ)) ≫
        (stalkTensorComplexIso R x K' L').hom =
      (stalkTensorComplexIso R x K L).hom ≫
        HomologicalComplex.mapBifunctorMap (stalkComplexMap R x a) (stalkComplexMap R x b)
          (MonoidalCategory.curriedTensor (ModuleCat.{u}
            (TopCat.Presheaf.stalk (C := RingCat.{u})
              (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)))
          (ComplexShape.up ℤ) := by
  let := fun n : ℤ => stalkFunctor_preservesAntidiagonalCoproducts
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x n
  apply CategoryTheory.Functor.mapBifunctorTotalIso_hom_naturality
  all_goals exact fun f N => stalkTensorIso_naturality_left (ringedSpaceOfSheaf R) x f N

end DCAG.Cohomology.FlasqueReduction

end

end
