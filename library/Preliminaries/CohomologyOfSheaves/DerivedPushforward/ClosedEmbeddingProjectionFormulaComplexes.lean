/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
ClosedEmbeddingProjectionFormulaComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TensorProductCompatibility
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaStalks
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingPushforwardColimits
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
import Preliminaries.ModulesOnSites.TensorUnit

/-!
# The projection formula for a closed embedding, for complexes

Let `f : X ⟶ Y` be a morphism of ringed spaces that is a homeomorphism onto a closed subset of `Y`.
For complexes `A` of `O_X`-modules and `B` of `O_Y`-modules there is an isomorphism
`Tot(f_* A ⊗ B) ≅ f_* Tot(A ⊗ f^* B)`. It is given by the projection formula for sheaves of modules
in each bidegree.

## Main definitions

* `DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes.projectionBicomplexIso`: the
  isomorphism of double complexes.
* `DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes.complexProjectionFormulaIso`: the
  isomorphism of total complexes.

## References

* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.RingedSpace DCAG.ProjectionFormula
open DCAG.SheafOfModules.Tensor (sheafTensor tensorComplex)
open DCAG.Cohomology.ClosedEmbeddingPushforward
open scoped CategoryTheory.Prod

universe u

noncomputable section

namespace DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes

attribute [local implicit_reducible] structureSheafRing TopCat.Sheaf
attribute [local instance_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ### The two one-sided naturalities, at the `sheafTensor` presentation -/

/-- The projection formula morphism `f_* G ⊗ H ⟶ f_*(G ⊗ f^* H)` for sheaves of modules is natural
in `H`. -/
lemma projectionFormulaMap'_natural_right (G : SheafOfModules.{u} (structureRingSheaf X))
    {H H' : SheafOfModules.{u} (structureRingSheaf Y)} (k : H ⟶ H') :
    ((sheafTensor.{u, u, u, u, u} Y.sheaf).obj ((pushforwardFunctor f).obj G)).map k ≫
        projectionFormulaMap' f G H' =
      projectionFormulaMap' f G H ≫ (pushforwardFunctor f).map
        (((sheafTensor.{u, u, u, u, u} X.sheaf).obj G).map ((pullbackFunctor f).map k)) := by
  have sourceMap :=
    (congrArg
      (fun morphism ↦ (Functor.uncurry.obj (sheafTensor.{u, u, u, u, u} Y.sheaf)).map
        (morphism ×ₘ k)) ((pushforwardFunctor f).map_id G)).trans
      ((DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Y.sheaf
        (𝟙 ((pushforwardFunctor f).obj G)) k).trans
        (DCAG.SheafOfModules.Tensor.sheafTensor_obj_map Y.sheaf
          ((pushforwardFunctor f).obj G) k).symm)
  have targetMap :=
    (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf
      (𝟙 G) ((pullbackFunctor f).map k)).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_obj_map X.sheaf G
        ((pullbackFunctor f).map k)).symm
  rw [← sourceMap, ← targetMap]
  exact projectionFormulaMap'_natural f (𝟙 G) k

/-- The projection formula morphism `f_* G ⊗ H ⟶ f_*(G ⊗ f^* H)` for sheaves of modules is natural
in `G`. -/
lemma projectionFormulaMap'_natural_left {G G' : SheafOfModules.{u} (structureRingSheaf X)}
    (g : G ⟶ G') (H : SheafOfModules.{u} (structureRingSheaf Y)) :
    ((sheafTensor.{u, u, u, u, u} Y.sheaf).map ((pushforwardFunctor f).map g)).app H ≫
        projectionFormulaMap' f G' H =
      projectionFormulaMap' f G H ≫ (pushforwardFunctor f).map
        (((sheafTensor.{u, u, u, u, u} X.sheaf).map g).app ((pullbackFunctor f).obj H)) := by
  have sourceMap :=
    (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Y.sheaf
      ((pushforwardFunctor f).map g) (𝟙 H)).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_map_app Y.sheaf
        ((pushforwardFunctor f).map g) H).symm
  have targetMap :=
    (congrArg
      (fun morphism ↦ (Functor.uncurry.obj (sheafTensor.{u, u, u, u, u} X.sheaf)).map
        (g ×ₘ morphism)) ((pullbackFunctor f).map_id H)).trans
      ((DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf g
        (𝟙 ((pullbackFunctor f).obj H))).trans
        (DCAG.SheafOfModules.Tensor.sheafTensor_map_app X.sheaf g
          ((pullbackFunctor f).obj H)).symm)
  rw [← sourceMap, ← targetMap]
  exact projectionFormulaMap'_natural f g (𝟙 H)

/-! ### The termwise isomorphism of bicomplexes -/

/-- For a homeomorphism `f` onto a closed subset and complexes `A` and `B`, the isomorphism of the
double complexes `f_* A^i ⊗ B^j` and `f_*(A^i ⊗ f^* B^j)`. -/
def projectionBicomplexIso
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base))
    (A : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (B : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :
    (((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj
        (((modulePushforward f).mapHomologicalComplex (.up ℤ)).obj A)).obj B ≅
      (letI : (modulePushforward f).Additive :=
        modulePushforward_additive f
       HomologicalComplex₂.TotalMap.mapBicomplex
        (C := SheafOfModules.{u} (structureSheafRing X))
        (D := SheafOfModules.{u} (structureSheafRing Y)) (modulePushforward f)
        ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
            (.up ℤ) (.up ℤ)).obj A).obj
          (((modulePullback f).mapHomologicalComplex (.up ℤ)).obj B))) :=
  letI : (modulePushforward f).Additive :=
    modulePushforward_additive f
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ HomologicalComplex.Hom.isoOfComponents
      (fun j ↦ DCAG.ClosedEmbeddingProjectionFormula.projectionFormulaIso f (A.X i) (B.X j) hf)
      (fun j j' _ ↦ (projectionFormulaMap'_natural_right f (A.X i) (B.d j j')).symm))
    (fun i i' _ ↦ by
      ext j : 1
      exact (projectionFormulaMap'_natural_left f (A.d i i') (B.X j)).symm)

/-! ### The projection formula for complexes -/

/-- For a homeomorphism `f` onto a closed subset and complexes `A` of `O_X`-modules and `B` of
`O_Y`-modules, the isomorphism `Tot(f_* A ⊗ B) ≅ f_* Tot(A ⊗ f^* B)`. -/
@[stacks 0B55 "for complexes of modules"]
def complexProjectionFormulaIso
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base))
    (A : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (B : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :
    ((tensorComplex Y.sheaf).obj
        (((modulePushforward f).mapHomologicalComplex (.up ℤ)).obj A)).obj B ≅
      ((modulePushforward f).mapHomologicalComplex (.up ℤ)).obj
        (((tensorComplex X.sheaf).obj A).obj
          (((modulePullback f).mapHomologicalComplex (.up ℤ)).obj B)) := by
  letI : (modulePushforward f).Additive := modulePushforward_additive f
  letI : (Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} Y
  letI : (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} X
  let e := projectionBicomplexIso f hf A B
  letI := HomologicalComplex₂.hasTotal_of_iso e (.up ℤ)
  have h := isIso_totalMap_modulePushforward f hf
    ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
        (.up ℤ) (.up ℤ)).obj A).obj
      (((modulePullback f).mapHomologicalComplex (.up ℤ)).obj B))
  exact HomologicalComplex₂.total.mapIso e (.up ℤ) ≪≫ @asIso _ _ _ _ _ h

end DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes

end

end
