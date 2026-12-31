/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
ClosedEmbeddingProjectionFormulaMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaSummands

/-!
# The projection formula for complexes and the adjunction

Let `f : X ⟶ Y` be a morphism of ringed spaces that is a homeomorphism onto a closed subset of `Y`.
The isomorphism `Tot(f_* A ⊗ B) ≅ f_* Tot(A ⊗ f^* B)` corresponds under `f^* ⊣ f_*` to the morphism
`f^* Tot(f_* A ⊗ B) ⟶ Tot(f^* f_* A ⊗ f^* B) ⟶ Tot(A ⊗ f^* B)`.

## Main results

* `DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes.projectionFormulaTotalIso_mate`: the
  statement.

## References

* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.RingedSpace DCAG.ProjectionFormula
open DCAG.SheafOfModules.Tensor (sheafTensor tensorComplex)
open DCAG.Cohomology.DerivedPullbackTensor (pullbackComplex comparisonAppIso)
open DCAG.Cohomology.NaiveCupProductOnRingedSpaces (pushforwardComplex complexAdjunction
  complexAdjunction_counit_app_f)
open scoped CategoryTheory.Prod

universe u

/-! ### The transpose of a composite, in the abstract -/

section Abstract

variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}

/-- Let `L ⊣ R` be an adjunction, `u : S ⟶ R T` and `v : T ⟶ N`. Then
`L u ≫ L (R v) ≫ ε_N = (L u ≫ ε_T) ≫ v`. -/
lemma map_comp_map_map_comp_counit (adj : L ⊣ R) {S : C} {T N : D}
    (u : S ⟶ R.obj T) (v : T ⟶ N) :
    L.map u ≫ L.map (R.map v) ≫ adj.counit.app N =
      (L.map u ≫ adj.counit.app T) ≫ v := by
  rw [Category.assoc]
  exact congrArg (L.map u ≫ ·) (adj.counit_naturality v)

end Abstract

namespace DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes

attribute [local implicit_reducible] TopCat.Sheaf DCAG.KFlat.modulePullback
  DCAG.KFlat.modulePushforward CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ### Compatibilities on the summands -/
/-- The pullback of `Φ`, restricted to the summand of bidegree `(p, q)`, is the pullback of the
projection formula morphism of that bidegree. -/
private lemma map_ιTotal_comp_map_hom_comp
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ)
    (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (Φ : ((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B ≅
        (pushforwardComplex f).obj
          (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)))
    (hΦ : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
              ((pushforwardComplex f).obj A)).obj B)
            (.up ℤ) p q n hpq ≫ Φ.hom.f n =
        projectionFormulaMap' f (A.X p) (B.X q) ≫
          (DCAG.KFlat.modulePushforward f).map
            (HomologicalComplex₂.ιTotal
              ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
                (.up ℤ) (.up ℤ)).obj A).obj
                ((pullbackComplex f).obj B))
              (.up ℤ) p q n hpq))
    (p q n : ℤ) (hpq : p + q = n)
    {Z : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X} (g : _ ⟶ Z) :
    (DCAG.KFlat.modulePullback f).map
          (HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
              ((pushforwardComplex f).obj A)).obj B)
            (.up ℤ) p q n hpq) ≫
        (DCAG.KFlat.modulePullback f).map (Φ.hom.f n) ≫ g =
      (DCAG.KFlat.modulePullback f).map (projectionFormulaMap' f (A.X p) (B.X q)) ≫
        (DCAG.KFlat.modulePullback f).map
          ((DCAG.KFlat.modulePushforward f).map
            (HomologicalComplex₂.ιTotal
              ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
                (.up ℤ) (.up ℤ)).obj
                A).obj ((pullbackComplex f).obj B))
              (.up ℤ) p q n hpq)) ≫ g := by
  rw [← Category.assoc,
    ((DCAG.KFlat.modulePullback f).map_comp
      (HomologicalComplex₂.ιTotal
        ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj
          ((pushforwardComplex f).obj A)).obj B)
        (.up ℤ) p q n hpq)
      (Φ.hom.f n)).symm,
    hΦ p q n hpq]
  exact (congrArg (· ≫ g) ((DCAG.KFlat.modulePullback f).map_comp _ _)).trans
    (Category.assoc _ _ _)

/-- On the summand of bidegree `(p, q)`, the pullback of `Φ` followed by the counit is the
comparison `f^*(f_* A^p ⊗ B^q) ⟶ f^* f_* A^p ⊗ f^* B^q` followed by the counit in the first
factor. -/
private lemma ιTotal_comp_map_hom_comp_counit
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ)
    (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (Φ : ((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B ≅
        (pushforwardComplex f).obj
          (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)))
    (hΦ : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
              ((pushforwardComplex f).obj A)).obj B)
            (.up ℤ) p q n hpq ≫ Φ.hom.f n =
        projectionFormulaMap' f (A.X p) (B.X q) ≫
          (DCAG.KFlat.modulePushforward f).map
            (HomologicalComplex₂.ιTotal
              ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
                (.up ℤ) (.up ℤ)).obj A).obj
                ((pullbackComplex f).obj B))
              (.up ℤ) p q n hpq))
    (p q n : ℤ) (hpq : p + q = n) :
    (DCAG.KFlat.modulePullback f).map
          (HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
              ((pushforwardComplex f).obj A)).obj B)
            (.up ℤ) p q n hpq) ≫
        (DCAG.KFlat.modulePullback f).map (Φ.hom.f n) ≫
          (modulePullbackPushforwardAdjunction f).counit.app
            ((((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)).X n) =
      (comparisonAppIso f ((DCAG.KFlat.modulePushforward f).obj (A.X p)) (B.X q)).hom ≫
        ((sheafTensor.{u, u, u, u, u} X.sheaf).map
            ((modulePullbackPushforwardAdjunction f).counit.app (A.X p))).app
            ((DCAG.KFlat.modulePullback f).obj (B.X q)) ≫
          HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj A).obj
              ((pullbackComplex f).obj B))
            (.up ℤ) p q n hpq := by
  rw [map_ιTotal_comp_map_hom_comp f A B Φ hΦ p q n hpq]
  exact ((map_comp_map_map_comp_counit (modulePullbackPushforwardAdjunction f) _ _).trans
    (congrArg (· ≫ _)
      (map_projectionFormulaMap'_comp_counit f (A.X p) (B.X q)))).trans
    (Category.assoc _ _ _)

/-- Let `Φ : Tot(f_* A ⊗ B) ≅ f_* Tot(A ⊗ f^* B)` be an isomorphism that is the projection formula
morphism in each bidegree. Then `Φ` corresponds under `f^* ⊣ f_*` to the comparison followed by the
counit in the first factor. -/
theorem projectionFormulaTotalIso_mate
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ)
    (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (Φ : ((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B ≅
        (pushforwardComplex f).obj
          (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)))
    (hΦ : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
              ((pushforwardComplex f).obj A)).obj B)
            (.up ℤ) p q n hpq ≫ Φ.hom.f n =
        projectionFormulaMap' f (A.X p) (B.X q) ≫
          (DCAG.KFlat.modulePushforward f).map
            (HomologicalComplex₂.ιTotal
              ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
                (.up ℤ) (.up ℤ)).obj A).obj
                ((pullbackComplex f).obj B))
              (.up ℤ) p q n hpq))
    (ϑ : HomologicalComplex₂.total
            ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
              ((pullbackComplex f).obj ((pushforwardComplex f).obj A))).obj
              ((pullbackComplex f).obj B)) (.up ℤ) ⟶
        (pullbackComplex f).obj
          (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B))
    (hϑ : ∀ (p q n : ℤ) (hpq : p + q = n)
        {Z : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X}
        (g : (DCAG.KFlat.modulePullback f).obj
            ((((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B).X n) ⟶ Z),
      HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
              ((pullbackComplex f).obj ((pushforwardComplex f).obj A))).obj
              ((pullbackComplex f).obj B))
            (.up ℤ) p q n hpq ≫ ϑ.f n ≫ g =
        (comparisonAppIso f ((DCAG.KFlat.modulePushforward f).obj (A.X p)) (B.X q)).inv ≫
          (DCAG.KFlat.modulePullback f).map
            (HomologicalComplex₂.ιTotal
              ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex
                (.up ℤ) (.up ℤ)).obj
                ((pushforwardComplex f).obj A)).obj B)
              (.up ℤ) p q n hpq) ≫ g)
    (μ : HomologicalComplex₂.total
            ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
              ((pullbackComplex f).obj ((pushforwardComplex f).obj A))).obj
              ((pullbackComplex f).obj B)) (.up ℤ) ⟶
        ((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B))
    (hμ : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
              ((pullbackComplex f).obj ((pushforwardComplex f).obj A))).obj
              ((pullbackComplex f).obj B))
            (.up ℤ) p q n hpq ≫ μ.f n =
        ((sheafTensor.{u, u, u, u, u} X.sheaf).map
            ((modulePullbackPushforwardAdjunction f).counit.app (A.X p))).app
            ((DCAG.KFlat.modulePullback f).obj (B.X q)) ≫
          HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj A).obj
              ((pullbackComplex f).obj B))
            (.up ℤ) p q n hpq) :
    ϑ ≫ (pullbackComplex f).map Φ.hom ≫
        (complexAdjunction f).counit.app
          (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)) =
      μ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext (.up ℤ)
  intro p q hpq
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplex_obj_X]
  rw [hμ p q n hpq, complexAdjunction_counit_app_f, hϑ p q n hpq]
  exact (congrArg
    ((comparisonAppIso f ((DCAG.KFlat.modulePushforward f).obj (A.X p)) (B.X q)).inv ≫ ·)
    (ιTotal_comp_map_hom_comp_counit f A B Φ hΦ p q n hpq)).trans
    (Iso.inv_hom_id_assoc _ _)

end DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes

end
