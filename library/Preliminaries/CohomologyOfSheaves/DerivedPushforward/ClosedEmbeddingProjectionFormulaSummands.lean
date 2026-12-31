/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
ClosedEmbeddingProjectionFormulaSummands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.NaiveCupProduct

/-!
# The projection formula for complexes in each bidegree

Let `f : X ⟶ Y` be a morphism of ringed spaces that is a homeomorphism onto a closed subset of `Y`.
The isomorphism `Tot(f_* A ⊗ B) ≅ f_* Tot(A ⊗ f^* B)` is given on the summand of bidegree `(p, q)`
by the projection formula for `A^p` and `B^q`.

## Main results

* `DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes.ι_complexProjectionFormulaIso_hom`: the
  statement.
* `DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes.map_projectionFormulaMap'_comp_counit`:
  the projection formula morphism corresponds under `f^* ⊣ f_*` to the comparison followed by the
  counit.

## References

* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.RingedSpace DCAG.ProjectionFormula
open DCAG.SheafOfModules.Tensor (sheafTensor)
open DCAG.Cohomology.ClosedEmbeddingPushforward
open DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes
open DCAG.Cohomology.DerivedPullbackTensor (pullbackComplex)
open DCAG.Cohomology.NaiveCupProductOnRingedSpaces (pushforwardComplex)
open scoped CategoryTheory.Prod

universe u

/-! ### The summand formula in the abstract -/

section Abstract

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂}
  [DecidableEq I₁₂] [TotalComplexShape c₁ c₂ c₁₂]

/-- Let `G` be an additive functor, `L` a double complex and `φ : K ⟶ G(L)` a morphism of double
complexes. On the summand of bidegree `(p, q)`, the morphism `Tot(K) ⟶ Tot(G(L)) ⟶ G(Tot(L))` is the
component of `φ`. -/
lemma ι_total_map_comp_totalMap (G : C ⥤ D) [G.Additive]
    (L : HomologicalComplex₂ C c₁ c₂) [L.HasTotal c₁₂]
    (K : HomologicalComplex₂ D c₁ c₂) [K.HasTotal c₁₂]
    [(HomologicalComplex₂.TotalMap.mapBicomplex G L).HasTotal c₁₂]
    (φ : K ⟶ HomologicalComplex₂.TotalMap.mapBicomplex G L)
    (p : I₁) (q : I₂) (n : I₁₂) (hpq : ComplexShape.π c₁ c₂ c₁₂ (p, q) = n) :
    K.ιTotal c₁₂ p q n hpq ≫ (HomologicalComplex₂.total.map φ c₁₂).f n ≫
        (HomologicalComplex₂.TotalMap.totalMap (c₁₂ := c₁₂) G L).f n =
      (φ.f p).f q ≫ G.map (L.ιTotal c₁₂ p q n hpq) := by
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc]
  exact congrArg _ (HomologicalComplex₂.TotalMap.ι_totalMapf G L n p q hpq)

end Abstract

namespace DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes

attribute [local implicit_reducible] TopCat.Sheaf DCAG.KFlat.modulePullback
  DCAG.KFlat.modulePushforward CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ### The two tensor presentations, and the termwise morphism transposed -/

/-- The tensor product of a morphism `g : M ⟶ M'` with `N` is the tensor product of the pair
`(g, 𝟙 N)`. -/
lemma tensorSheaf_map_left_eq (Z : RingedSpace.{u, u})
    {M M' : SheafOfModules.{u} (structureRingSheaf Z)} (g : M ⟶ M')
    (N : SheafOfModules.{u} (structureRingSheaf Z)) :
    ((sheafTensor.{u, u, u, u, u} Z.sheaf).map g).app N =
      (Functor.uncurry.obj (sheafTensor.{u, u, u, u, u} Z.sheaf)).map (g ×ₘ 𝟙 N) :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Z.sheaf g (𝟙 N)).trans
    (DCAG.SheafOfModules.Tensor.sheafTensor_map_app Z.sheaf g N).symm).symm

/-- The pullback of the morphism `f_* G ⊗ H ⟶ f_*(G ⊗ f^* H)`, followed by the counit, is the
comparison `f^*(f_* G ⊗ H) ⟶ f^* f_* G ⊗ f^* H` followed by the counit in the first factor. -/
@[reassoc]
lemma map_projectionFormulaMap'_comp_counit (G : SheafOfModules.{u} (structureSheafRing X))
    (H : SheafOfModules.{u} (structureSheafRing Y)) :
    (modulePullback f).map (projectionFormulaMap' f G H) ≫
        (modulePullbackPushforwardAdjunction f).counit.app
          (((sheafTensor.{u, u, u, u, u} X.sheaf).obj G).obj ((modulePullback f).obj H)) =
      (DCAG.Cohomology.DerivedPullbackTensor.comparisonAppIso f
          ((modulePushforward f).obj G) H).hom ≫
        ((sheafTensor.{u, u, u, u, u} X.sheaf).map
          ((modulePullbackPushforwardAdjunction f).counit.app G)).app
          ((modulePullback f).obj H) := by
  have h := ((pullbackAdjunction f).homEquiv
      (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)))
        |>.obj ((pushforwardFunctor f).obj G, H))
      (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)))
        |>.obj (G, (pullbackFunctor f).obj H))).symm_apply_apply
    ((comparisonNatTrans f).app ((pushforwardFunctor f).obj G, H) ≫
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))).map
        ((pullbackAdjunction f).counit.app G ×ₘ 𝟙 ((pullbackFunctor f).obj H)))
  exact h.trans (congrArg
    (fun morphism ↦
      (comparisonNatTrans f).app ((pushforwardFunctor f).obj G, H) ≫ morphism)
    (tensorSheaf_map_left_eq X ((pullbackAdjunction f).counit.app G)
      ((pullbackFunctor f).obj H)).symm)

/-! ### The summand formula for the complex-level projection formula -/

/-- On the summand of bidegree `(p, q)`, the isomorphism `Tot(f_* A ⊗ B) ≅ f_* Tot(A ⊗ f^* B)` is
the projection formula morphism for `A^p` and `B^q`. -/
lemma ι_complexProjectionFormulaIso_hom
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base))
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ)
    (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex₂.ιTotal
          ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex
                (.up ℤ) (.up ℤ)).obj
            ((pushforwardComplex f).obj A)).obj B)
          (.up ℤ) p q n hpq ≫
        (complexProjectionFormulaIso f hf A B).hom.f n =
      projectionFormulaMap' f (A.X p) (B.X q) ≫
        (DCAG.KFlat.modulePushforward f).map
          (HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
                  (.up ℤ) (.up ℤ)).obj A).obj
              ((pullbackComplex f).obj B))
            (.up ℤ) p q n hpq) := by
  let : (modulePushforward f).Additive :=
    modulePushforward_additive f
  let : (Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} Y
  let : (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} X
  let : (DCAG.KFlat.modulePushforward f).Additive :=
    DCAG.KFlat.modulePushforward_additive f
  let := HomologicalComplex₂.hasTotal_of_iso (projectionBicomplexIso f hf A B) (.up ℤ)
  have key := ι_total_map_comp_totalMap (c₁₂ := ComplexShape.up ℤ)
    (DCAG.KFlat.modulePushforward f)
    ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
        (.up ℤ) (.up ℤ)).obj A).obj
      ((pullbackComplex f).obj B))
    ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj
      ((pushforwardComplex f).obj A)).obj B)
    (projectionBicomplexIso f hf A B).hom p q n hpq
  exact key

end DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes

end
