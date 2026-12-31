/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/FlasqueReductionOfTheCupProductSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.MapBifunctorHomotopyEquiv
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.AlgebraicTopology.DoldKan.PInfty
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono
public import Mathlib.Tactic.ENatToNat
public import Preliminaries.SheavesOnSpaces.Functors.Pullback.SectionsAndStalks
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.SimplicialMethods.SimplicialObject.CechConerve

/-!
# The stalk of a total tensor complex is natural

Let `𝒦^•` and `ℳ^•` be complexes of modules on a ringed space. The stalk of `Tot(𝒦^• ⊗ ℳ^•)` at a
point `x` is `Tot(𝒦^•_x ⊗ ℳ^•_x)`, by
`DCAG.SheafOfModules.KFlatStalkCriterion.stalkTensorComplexIso`. This isomorphism is natural in both
complexes.

## Main definitions

* `stalkComplexMap`: the stalk of a morphism of complexes of modules.

## Main results

* `stalkTensorComplexIso_hom_naturality`: the naturality.

## Implementation notes

The stalk of a complex is written with `stalkComplex`, as in `stalkTensorComplexIso`: the expression
by functors is definitionally equal, but instance search does not identify the two.

## References

* [Stacks Project, Tag 0FKV](https://stacks.math.columbia.edu/tag/0FKV)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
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
