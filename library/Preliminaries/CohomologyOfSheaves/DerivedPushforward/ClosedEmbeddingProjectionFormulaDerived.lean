/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
ClosedEmbeddingProjectionFormulaDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.LeftComparisonAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackNatTransAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TensorPullCompatibility
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TotalTensorComplexAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaMate
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CupProductAndDerivedPushforward
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaInvertibility
public import Preliminaries.CohomologyOfSheaves.Duality.ProjectionFormulaAdjunctionTranspose
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison

/-!
# The projection formula for a closed embedding

Let `f : X ⟶ Y` be a morphism of ringed spaces that is a homeomorphism onto a closed subset of `Y`.
The projection formula morphism `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for all `E` in
`D(O_X)` and `K` in `D(O_Y)`. For a complex that represents `E` and a K-flat complex that represents
`K`, it is given by the isomorphism of complexes `Tot(f_* A ⊗ B) ≅ f_* Tot(A ⊗ f^* B)`.

## Main definitions

* `DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes.derivedModelIso`: the isomorphism given
  by complexes.

## Main results

*
`DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes.projectionFormulaMap_eq_derivedModelIso`:
the projection formula morphism is this isomorphism.
* `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_isClosedEmbedding`: the
  projection formula.

## References

* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPullback
  derivedAdjunction)
open DCAG.DerivedTensor.RingedSite (canonicalDerivedTensorProduct derivedTensorProductFunctor)
open DCAG.SheafOfModules.Tensor (sheafTensor tensorComplex)
open DCAG.Cohomology.DerivedPullbackTensor (pullbackComplex comparisonAppIso
  derivedPullbackNatTrans derivedToTensorNatTrans pullbackTensorComplexNatIso
  derivedPullbackTensorIso derivedPullbackTensorIso_toTensor_comm
  ι_pullbackTensorComplexIsoOfIsIso_inv isIso_derivedPullbackNatTrans_app)
open DCAG.SheafOfModules.KFlatPullback (kFlat_modulePullback)
open DCAG.Cohomology.NaiveCupProductOnRingedSpaces (pushforwardComplex complexAdjunction)
open DCAG.Cohomology.CupProductAndDerivedPushforwardOnRingedSpaces (pushforwardComparisonQ
  derivedCounit_pushforwardComparisonQ)
open DCAG.Cohomology.ClosedEmbeddingPushforward (isIso_derivedPushforwardUnit_app)
open DCAG.Cohomology.DerivedProjectionFormula (uncurry_map_id_left uncurry_map_id_right)
open scoped CategoryTheory.Prod

universe u

/-! ### Adjunctions and tensor products -/

section Abstract

variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}

/-- Let `L ⊣ R` be an adjunction, `A` and `B` bifunctors and `α : A ⋙ L ⟶ (L × L) ⋙ B`. The morphism
`α` followed by the counit in the first factor is, on objects given by complexes, a composite of
four morphisms. -/
private lemma lhs_fac (adj : L ⊣ R)
    (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)
    {G : D} {H Pc TotY : C} {QfA QfB TotX TotX' TotYf : D}
    (pA : Pc ⟶ R.obj G) (cY : TotY ⟶ A.obj (Pc, H)) (cY' : A.obj (Pc, H) ⟶ TotY)
    (lA : L.obj Pc ⟶ QfA) (lB : L.obj H ⟶ QfB) (eA : QfA ⟶ G) (dB : QfB ⟶ L.obj H)
    (tX : B.obj (QfA, QfB) ⟶ TotX) (tX' : B.obj (G, QfB) ⟶ TotX')
    (m : TotX ⟶ TotX') (v : TotX' ⟶ B.obj (G, L.obj H))
    (lT : L.obj TotY ⟶ TotYf) (th : TotYf ⟶ TotX)
    (hcY : cY ≫ cY' = 𝟙 TotY)
    (hA : L.map pA ≫ adj.counit.app G = lA ≫ eA)
    (hB : lB ≫ dB = 𝟙 (L.obj H))
    (hv : tX' ≫ v = B.map (𝟙 G ×ₘ dB))
    (hm : B.map (eA ×ₘ 𝟙 QfB) ≫ tX' = tX ≫ m)
    (hFP0 : α.app (Pc, H) ≫ B.map (lA ×ₘ lB) ≫ tX = L.map cY' ≫ lT ≫ th) :
    L.map (cY ≫ A.map (pA ×ₘ 𝟙 H)) ≫ α.app (R.obj G, H) ≫
        B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)) = lT ≫ th ≫ m ≫ v := by
  have hnat : L.map (A.map (pA ×ₘ 𝟙 H)) ≫ α.app (R.obj G, H) =
      α.app (Pc, H) ≫ B.map (L.map pA ×ₘ L.map (𝟙 H)) := α.naturality (pA ×ₘ 𝟙 H)
  have hpair : (L.map pA ≫ adj.counit.app G) ×ₘ (𝟙 (L.obj H) ≫ 𝟙 (L.obj H)) =
      (lA ≫ eA) ×ₘ (lB ≫ dB) := by
    rw [hA, Category.id_comp, hB]
  have hcomb : B.map (L.map pA ×ₘ 𝟙 (L.obj H)) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)) =
      B.map (lA ×ₘ lB) ≫ B.map (eA ×ₘ dB) :=
    ((B.map_comp _ _).symm.trans (congrArg B.map hpair)).trans (B.map_comp _ _)
  have hsplit0 : (eA ≫ 𝟙 G) ×ₘ (𝟙 QfB ≫ dB) = eA ×ₘ dB := by
    rw [Category.comp_id, Category.id_comp]
  have hsplit : B.map (eA ×ₘ dB) = B.map (eA ×ₘ 𝟙 QfB) ≫ B.map (𝟙 G ×ₘ dB) :=
    (congrArg B.map hsplit0).symm.trans (B.map_comp (eA ×ₘ 𝟙 QfB) (𝟙 G ×ₘ dB))
  rw [CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hnat, CategoryTheory.Functor.map_id, hcomb, hsplit, ← hv, reassoc_of% hm,
    reassoc_of% hFP0, ← Category.assoc (L.map cY), ← CategoryTheory.Functor.map_comp, hcY,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Let `L ⊣ R` be an adjunction. The image under `L` of the projection formula morphism of
complexes, followed by the counit, is a composite of four morphisms. -/
private lemma rhs_fac (adj : L ⊣ R) {TotY Pn : C} {TotX TotX' TotYf QfN N : D}
    (m : TotX ⟶ TotX') (v : TotX' ⟶ N)
    (lT : L.obj TotY ⟶ TotYf) (th : TotYf ⟶ TotX) (qc : TotY ⟶ Pn) (pN : Pn ⟶ R.obj TotX')
    (lN : L.obj Pn ⟶ QfN) (eN : QfN ⟶ TotX') (cqn : TotYf ⟶ QfN)
    (hmate : th ≫ m = cqn ≫ eN)
    (hlam : L.map qc ≫ lN = lT ≫ cqn)
    (hN : L.map pN ≫ adj.counit.app TotX' = lN ≫ eN) :
    L.map (qc ≫ pN ≫ R.map v) ≫ adj.counit.app N = lT ≫ th ≫ m ≫ v := by
  have h1 : L.map pN ≫ L.map (R.map v) ≫ adj.counit.app N = lN ≫ eN ≫ v := by
    rw [map_comp_map_map_comp_counit adj pN v, hN, Category.assoc]
  have h2 : L.map qc ≫ lN ≫ eN ≫ v = lT ≫ th ≫ m ≫ v := by
    rw [← Category.assoc (L.map qc), hlam, Category.assoc, ← Category.assoc cqn, ← hmate,
      Category.assoc]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    Category.assoc, h1, h2]

/-- If both sides of the projection formula factor through a common composite, then the morphism
given by complexes corresponds under the adjunction to the comparison followed by the counit in the
first factor. -/
private lemma map_comp_counit_of_fac (adj : L ⊣ R)
    (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)
    {G : D} {H Pc TotY Pn : C} {TotX TotX' TotYf : D}
    (pA : Pc ⟶ R.obj G) (σ : A.obj (R.obj G, H) ⟶ TotY) (cY : TotY ⟶ A.obj (Pc, H))
    (m : TotX ⟶ TotX') (v : TotX' ⟶ B.obj (G, L.obj H))
    (lT : L.obj TotY ⟶ TotYf) (th : TotYf ⟶ TotX) (qc : TotY ⟶ Pn) (pN : Pn ⟶ R.obj TotX')
    (hσ : σ ≫ cY ≫ A.map (pA ×ₘ 𝟙 H) = 𝟙 (A.obj (R.obj G, H)))
    (hlhs : L.map (cY ≫ A.map (pA ×ₘ 𝟙 H)) ≫ α.app (R.obj G, H) ≫
      B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)) = lT ≫ th ≫ m ≫ v)
    (hrhs : L.map (qc ≫ pN ≫ R.map v) ≫ adj.counit.app (B.obj (G, L.obj H)) =
      lT ≫ th ≫ m ≫ v) :
    L.map (σ ≫ qc ≫ pN ≫ R.map v) ≫ adj.counit.app (B.obj (G, L.obj H)) =
      α.app (R.obj G, H) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)) := by
  calc L.map (σ ≫ qc ≫ pN ≫ R.map v) ≫ adj.counit.app (B.obj (G, L.obj H))
      = L.map σ ≫ L.map (qc ≫ pN ≫ R.map v) ≫ adj.counit.app (B.obj (G, L.obj H)) := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = L.map σ ≫ L.map (cY ≫ A.map (pA ×ₘ 𝟙 H)) ≫ α.app (R.obj G, H) ≫
          B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)) := by rw [hrhs, hlhs]
    _ = α.app (R.obj G, H) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)) := by
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hσ,
          CategoryTheory.Functor.map_id, Category.id_comp]

/-- A functor preserves an equation between two-fold composites. -/
private lemma map_comp_eq_map_comp (F : C ⥤ D) {W X Y Z : C} {a : W ⟶ X} {b : X ⟶ Z}
    {c : W ⟶ Y} {d : Y ⟶ Z} (h : a ≫ b = c ≫ d) : F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, ← F.map_comp, h]

end Abstract

namespace DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] TopCat.Sheaf DCAG.KFlat.modulePullback
  DCAG.KFlat.modulePushforward CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ### The two summand identities the mate identity asks for -/

/-- On the summand of bidegree `(p, q)`, the morphism `Tot(f^* A ⊗ f^* B) ⟶ f^* Tot(A ⊗ B)` is the
one for sheaves of modules. -/
private lemma ιTotal_comp_pullbackTensorComplexNatIso_inv_app_comp
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ)
    (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (p q n : ℤ) (hpq : p + q = n)
    {Z : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X}
    (g : (DCAG.KFlat.modulePullback f).obj
        ((((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B).X n) ⟶ Z) :
    HomologicalComplex₂.ιTotal
          ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
            ((pullbackComplex f).obj ((pushforwardComplex f).obj A))).obj
            ((pullbackComplex f).obj B))
          (.up ℤ) p q n hpq ≫
        ((pullbackTensorComplexNatIso f).inv.app ((pushforwardComplex f).obj A, B)).f n ≫ g =
      (comparisonAppIso f ((DCAG.KFlat.modulePushforward f).obj (A.X p)) (B.X q)).inv ≫
        (DCAG.KFlat.modulePullback f).map
          (HomologicalComplex₂.ιTotal
            ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex
                (.up ℤ) (.up ℤ)).obj
              ((pushforwardComplex f).obj A)).obj B)
            (.up ℤ) p q n hpq) ≫ g := by
  have h : HomologicalComplex₂.ιTotal
        ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj
          ((pullbackComplex f).obj ((pushforwardComplex f).obj A))).obj
          ((pullbackComplex f).obj B))
        (.up ℤ) p q n hpq ≫
      ((pullbackTensorComplexNatIso f).inv.app ((pushforwardComplex f).obj A, B)).f n =
    (comparisonAppIso f ((DCAG.KFlat.modulePushforward f).obj (A.X p)) (B.X q)).inv ≫
      (DCAG.KFlat.modulePullback f).map
        (HomologicalComplex₂.ιTotal
          ((((sheafTensor.{u, u, u, u, u} Y.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
            ((pushforwardComplex f).obj A)).obj B)
          (.up ℤ) p q n hpq) :=
    ι_pullbackTensorComplexIsoOfIsIso_inv f ((pushforwardComplex f).obj A) B p q n hpq
  exact ((Category.assoc _ _ g).symm.trans (congrArg (· ≫ g) h)).trans (Category.assoc _ _ _)

/-- On the summand of bidegree `(p, q)`, the morphism `Tot(f^* f_* A ⊗ f^* B) ⟶ Tot(A ⊗ f^* B)`
given by the counit is the counit in the first factor. -/
private lemma ιTotal_comp_mapBifunctorMap_counit
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ)
    (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex₂.ιTotal
          ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj
            ((pullbackComplex f).obj ((pushforwardComplex f).obj A))).obj
            ((pullbackComplex f).obj B))
          (.up ℤ) p q n hpq ≫
        (HomologicalComplex.mapBifunctorMap ((complexAdjunction f).counit.app A)
          (𝟙 ((pullbackComplex f).obj B)) (sheafTensor X.sheaf) (ComplexShape.up ℤ)).f n =
      ((sheafTensor X.sheaf).map
          ((modulePullbackPushforwardAdjunction f).counit.app (A.X p))).app
          ((DCAG.KFlat.modulePullback f).obj (B.X q)) ≫
        HomologicalComplex₂.ιTotal
          ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
              (.up ℤ) (.up ℤ)).obj A).obj
            ((pullbackComplex f).obj B))
          (.up ℤ) p q n hpq := by
  have h := HomologicalComplex.ι_mapBifunctorMap ((complexAdjunction f).counit.app A)
    (𝟙 ((pullbackComplex f).obj B)) (sheafTensor X.sheaf) (ComplexShape.up ℤ) p q n hpq
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

/-! ### The complex-level mate identity, with the comparison inverted -/

/-- Let `Φ : Tot(f_* A ⊗ B) ≅ f_* Tot(A ⊗ f^* B)` be given by the projection formula in each
bidegree. Then `Φ` corresponds under `f^* ⊣ f_*` to the morphism `f^* Tot(f_* A ⊗ B) ⟶ Tot(f^* f_* A
⊗ f^* B) ⟶ Tot(A ⊗ f^* B)`. -/
private lemma pullbackTensorComplexNatIso_hom_app_comp_mapBifunctorMap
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
        DCAG.ProjectionFormula.projectionFormulaMap' f (A.X p) (B.X q) ≫
          (DCAG.KFlat.modulePushforward f).map
            (HomologicalComplex₂.ιTotal
              ((((sheafTensor.{u, u, u, u, u} X.sheaf).mapBifunctorHomologicalComplex
                  (.up ℤ) (.up ℤ)).obj A).obj
                ((pullbackComplex f).obj B))
              (.up ℤ) p q n hpq)) :
    (pullbackTensorComplexNatIso f).hom.app ((pushforwardComplex f).obj A, B) ≫
        HomologicalComplex.mapBifunctorMap ((complexAdjunction f).counit.app A)
          (𝟙 ((pullbackComplex f).obj B)) (sheafTensor X.sheaf) (ComplexShape.up ℤ) =
      (pullbackComplex f).map Φ.hom ≫
        (complexAdjunction f).counit.app (((tensorComplex X.sheaf).obj A).obj
          ((pullbackComplex f).obj B)) := by
  have hmate := projectionFormulaTotalIso_mate f A B Φ hΦ
    ((pullbackTensorComplexNatIso f).inv.app ((pushforwardComplex f).obj A, B))
    (fun p q n hpq _ g ↦
      ιTotal_comp_pullbackTensorComplexNatIso_inv_app_comp f A B p q n hpq g)
    (HomologicalComplex.mapBifunctorMap ((complexAdjunction f).counit.app A)
      (𝟙 ((pullbackComplex f).obj B)) (sheafTensor X.sheaf) (ComplexShape.up ℤ))
    (fun p q n hpq ↦ ιTotal_comp_mapBifunctorMap_counit f A B p q n hpq)
  exact (congrArg ((pullbackTensorComplexNatIso f).hom.app
      ((pushforwardComplex f).obj A, B) ≫ ·) hmate.symm).trans
    (Iso.hom_inv_id_app_assoc (pullbackTensorComplexNatIso f)
      ((pushforwardComplex f).obj A, B) _)

/-! ### The comparison `f_* ⟶ Rf_*` is invertible along a closed embedding -/

/-- For a homeomorphism `f` onto a closed subset and a complex `C` of `O_X`-modules, the comparison
`Q(f_* C) ⟶ Rf_*(Q C)` is an isomorphism. -/
lemma isIso_pushforwardComparisonQ
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base))
    (Cx : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ) :
    IsIso (pushforwardComparisonQ f Cx) := by
  have h1 : IsIso (((DerivedCategory.quotientCompQhIso
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)).app
        ((pushforwardComplex f).obj Cx)).inv) := inferInstance
  have h2 := isIso_derivedPushforwardUnit_app f hf
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj Cx)
  have h3 : IsIso ((derivedPushforward f).map
      (((DerivedCategory.quotientCompQhIso
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).app Cx).hom)) :=
    ((derivedPushforward f).mapIso ((DerivedCategory.quotientCompQhIso
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).app Cx)).isIso_hom
  dsimp only [pushforwardComparisonQ]
  exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 h3)

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### The canonical morphism to the total tensor product -/

/-! ### The two endpoint comparisons, on representatives -/

variable (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base))
  (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ)
  (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
  (hB : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y B)

include hf hB

/-- For a K-flat complex `B`, the isomorphism `Tot(f_* A ⊗ B) ≅ Rf_* A ⊗^L B` in `D(O_Y)`. -/
def sourceModelIso :
    DerivedCategory.Q.obj (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B) ≅
      (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).obj
        ((derivedPushforward f).obj (DerivedCategory.Q.obj A), DerivedCategory.Q.obj B) :=
  ((canonicalDerivedTensorProduct Y.sheaf).comparisonRight
      ((pushforwardComplex f).obj A) B hB).symm ≪≫
    (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).mapIso
      (Iso.prod (@asIso _ _ _ _ _ (isIso_pushforwardComparisonQ f hf A))
        (Iso.refl (DerivedCategory.Q.obj B)))

/-- For a K-flat complex `B`, the isomorphism `Tot(A ⊗ f^* B) ≅ A ⊗^L Lf^* B` in `D(O_X)`. -/
def targetModelIso :
    DerivedCategory.Q.obj (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)) ≅
      (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).obj
        (DerivedCategory.Q.obj A, (derivedPullback f).obj (DerivedCategory.Q.obj B)) :=
  ((canonicalDerivedTensorProduct X.sheaf).comparisonRight A ((pullbackComplex f).obj B)
      (kFlat_modulePullback f B hB)).symm ≪≫
    (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).mapIso
      (Iso.prod (Iso.refl (DerivedCategory.Q.obj A))
        (@asIso _ _ _ _ _ (isIso_derivedPullbackNatTrans_app f B hB)).symm)

/-- For a K-flat complex `B`, the isomorphism `Rf_* A ⊗^L B ≅ Rf_*(A ⊗^L Lf^* B)` given by the
isomorphism `Tot(f_* A ⊗ B) ≅ f_* Tot(A ⊗ f^* B)` of complexes. -/
def derivedModelIso :
    (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).obj
        ((derivedPushforward f).obj (DerivedCategory.Q.obj A), DerivedCategory.Q.obj B) ≅
      (derivedPushforward f).obj
        ((Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).obj
          (DerivedCategory.Q.obj A, (derivedPullback f).obj (DerivedCategory.Q.obj B))) :=
  (sourceModelIso f hf A B hB).symm ≪≫
    DerivedCategory.Q.mapIso (complexProjectionFormulaIso f hf A B) ≪≫
    (@asIso _ _ _ _ _ (isIso_pushforwardComparisonQ f hf
      (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)))) ≪≫
    (derivedPushforward f).mapIso (targetModelIso f A B hB)

/-! ### Compatibilities of the comparisons -/

omit hf hB in
/-- The compatibility of `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` with total tensor products, for the
complexes `f_* A` and `B`. -/
private theorem derivedPullbackTensorIso_toTensor_comm_toTensor :
    (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj ((pushforwardComplex f).obj A), DerivedCategory.Q.obj B) ≫
        (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app ((pushforwardComplex f).obj A) ×ₘ
              (derivedPullbackNatTrans f).app B) ≫
          (canonicalDerivedTensorProduct X.sheaf).toTensor
            ((pullbackComplex f).obj ((pushforwardComplex f).obj A))
            ((pullbackComplex f).obj B) =
      (derivedPullback f).map
          ((canonicalDerivedTensorProduct Y.sheaf).toTensor ((pushforwardComplex f).obj A) B) ≫
        (derivedPullbackNatTrans f).app
            (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B) ≫
          DerivedCategory.Q.map
            ((pullbackTensorComplexNatIso f).hom.app ((pushforwardComplex f).obj A, B)) :=
  derivedPullbackTensorIso_toTensor_comm f ((pushforwardComplex f).obj A) B

/-- The inverse of `sourceModelIso`, followed by the two morphisms that define it, is the
identity. -/
private theorem sourceModelIso_inv_comp_comparisonRight_inv_comp :
    (sourceModelIso f hf A B hB).inv ≫
        ((canonicalDerivedTensorProduct Y.sheaf).comparisonRight
            ((pushforwardComplex f).obj A) B hB).inv ≫
          (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).map
            (pushforwardComparisonQ f A ×ₘ 𝟙 (DerivedCategory.Q.obj B)) =
      𝟙 ((Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).obj
        ((derivedPushforward f).obj (DerivedCategory.Q.obj A), DerivedCategory.Q.obj B)) :=
  (sourceModelIso f hf A B hB).inv_hom_id

omit [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] hf in
/-- For a K-flat complex `B`, the isomorphism `Tot(f_* A ⊗ B) ≅ f_* A ⊗^L B` is inverse to the
canonical morphism. -/
private theorem comparisonRight_inv_comp_toTensor :
    ((canonicalDerivedTensorProduct Y.sheaf).comparisonRight
          ((pushforwardComplex f).obj A) B hB).inv ≫
        (canonicalDerivedTensorProduct Y.sheaf).toTensor ((pushforwardComplex f).obj A) B =
      𝟙 (DerivedCategory.Q.obj
        (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B)) := by
  rw [(canonicalDerivedTensorProduct Y.sheaf).toTensor_eq_comparisonRight
    ((pushforwardComplex f).obj A) B hB, Iso.inv_hom_id]

omit hf in
/-- The factorization `lhs_fac` for the derived pullback and pushforward. -/
private theorem lhs_fac_geom
    (v : DerivedCategory.Q.obj (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)) ⟶
      (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).obj
        (DerivedCategory.Q.obj A, (derivedPullback f).obj (DerivedCategory.Q.obj B)))
    (hv : (canonicalDerivedTensorProduct X.sheaf).toTensor A ((pullbackComplex f).obj B) ≫ v =
      (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
        (𝟙 (DerivedCategory.Q.obj A) ×ₘ
          (@asIso _ _ _ _ _ (isIso_derivedPullbackNatTrans_app f B hB)).inv))
    (hcY : ((canonicalDerivedTensorProduct Y.sheaf).comparisonRight
          ((pushforwardComplex f).obj A) B hB).inv ≫
        (canonicalDerivedTensorProduct Y.sheaf).toTensor ((pushforwardComplex f).obj A) B =
      𝟙 (DerivedCategory.Q.obj
        (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B)))
    (hm : (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
          (DerivedCategory.Q.map ((complexAdjunction f).counit.app A) ×ₘ
            𝟙 (DerivedCategory.Q.obj ((pullbackComplex f).obj B))) ≫
        (canonicalDerivedTensorProduct X.sheaf).toTensor A ((pullbackComplex f).obj B) =
      (canonicalDerivedTensorProduct X.sheaf).toTensor
          ((pullbackComplex f).obj ((pushforwardComplex f).obj A)) ((pullbackComplex f).obj B) ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap
          ((complexAdjunction f).counit.app A) (𝟙 ((pullbackComplex f).obj B))
          (sheafTensor X.sheaf) (ComplexShape.up ℤ)))
    (hFP0 : (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj ((pushforwardComplex f).obj A), DerivedCategory.Q.obj B) ≫
        (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app ((pushforwardComplex f).obj A) ×ₘ
              (derivedPullbackNatTrans f).app B) ≫
          (canonicalDerivedTensorProduct X.sheaf).toTensor
            ((pullbackComplex f).obj ((pushforwardComplex f).obj A))
            ((pullbackComplex f).obj B) =
      (derivedPullback f).map
          ((canonicalDerivedTensorProduct Y.sheaf).toTensor ((pushforwardComplex f).obj A) B) ≫
        (derivedPullbackNatTrans f).app
            (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B) ≫
          DerivedCategory.Q.map
            ((pullbackTensorComplexNatIso f).hom.app ((pushforwardComplex f).obj A, B))) :
    (derivedPullback f).map
          (((canonicalDerivedTensorProduct Y.sheaf).comparisonRight
              ((pushforwardComplex f).obj A) B hB).inv ≫
            (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).map
              (pushforwardComparisonQ f A ×ₘ 𝟙 (DerivedCategory.Q.obj B))) ≫
        (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f).app
            ((derivedPushforward f).obj (DerivedCategory.Q.obj A), DerivedCategory.Q.obj B) ≫
          (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
            ((derivedAdjunction f).counit.app (DerivedCategory.Q.obj A) ×ₘ
              𝟙 ((derivedPullback f).obj (DerivedCategory.Q.obj B))) =
      (derivedPullbackNatTrans f).app
            (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B) ≫
          DerivedCategory.Q.map
              ((pullbackTensorComplexNatIso f).hom.app ((pushforwardComplex f).obj A, B)) ≫
            DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap
                ((complexAdjunction f).counit.app A) (𝟙 ((pullbackComplex f).obj B))
                (sheafTensor X.sheaf) (ComplexShape.up ℤ)) ≫
              v :=
  lhs_fac (derivedAdjunction f)
    (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf))
    (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf))
    (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f)
    (pA := pushforwardComparisonQ f A)
    (cY := ((canonicalDerivedTensorProduct Y.sheaf).comparisonRight
      ((pushforwardComplex f).obj A) B hB).inv)
    (cY' := (canonicalDerivedTensorProduct Y.sheaf).toTensor ((pushforwardComplex f).obj A) B)
    (lA := (derivedPullbackNatTrans f).app ((pushforwardComplex f).obj A))
    (lB := (derivedPullbackNatTrans f).app B)
    (eA := DerivedCategory.Q.map ((complexAdjunction f).counit.app A))
    (dB := (@asIso _ _ _ _ _ (isIso_derivedPullbackNatTrans_app f B hB)).inv)
    (tX := (canonicalDerivedTensorProduct X.sheaf).toTensor
      ((pullbackComplex f).obj ((pushforwardComplex f).obj A)) ((pullbackComplex f).obj B))
    (tX' := (canonicalDerivedTensorProduct X.sheaf).toTensor A ((pullbackComplex f).obj B))
    (m := DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap
      ((complexAdjunction f).counit.app A) (𝟙 ((pullbackComplex f).obj B))
      (sheafTensor X.sheaf) (ComplexShape.up ℤ)))
    (v := v)
    (lT := (derivedPullbackNatTrans f).app
      (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B))
    (th := DerivedCategory.Q.map
      ((pullbackTensorComplexNatIso f).hom.app ((pushforwardComplex f).obj A, B)))
    hcY (derivedCounit_pushforwardComparisonQ f A)
    (@asIso _ _ _ _ _ (isIso_derivedPullbackNatTrans_app f B hB)).hom_inv_id hv hm hFP0

omit [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] hf hB in
/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` is natural at the counit `f^* f_* A ⟶ A`. -/
private theorem map_counit_comp_toTensor :
    (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
          (DerivedCategory.Q.map ((complexAdjunction f).counit.app A) ×ₘ
            𝟙 (DerivedCategory.Q.obj ((pullbackComplex f).obj B))) ≫
        (canonicalDerivedTensorProduct X.sheaf).toTensor A ((pullbackComplex f).obj B) =
      (canonicalDerivedTensorProduct X.sheaf).toTensor
          ((pullbackComplex f).obj ((pushforwardComplex f).obj A)) ((pullbackComplex f).obj B) ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap
          ((complexAdjunction f).counit.app A) (𝟙 ((pullbackComplex f).obj B))
          (sheafTensor X.sheaf) (ComplexShape.up ℤ)) := by
  have h := (canonicalDerivedTensorProduct X.sheaf).toTensor_naturality
    ((complexAdjunction f).counit.app A) (𝟙 ((pullbackComplex f).obj B))
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [uncurry_map_id_right]
  exact h

omit [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] hB in
/-- The image of `pullbackTensorComplexNatIso_hom_app_comp_mapBifunctorMap` in the derived
category. -/
private theorem map_pullbackTensorComplexNatIso_hom_app_comp_map_mapBifunctorMap :
    DerivedCategory.Q.map
          ((pullbackTensorComplexNatIso f).hom.app ((pushforwardComplex f).obj A, B)) ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap
          ((complexAdjunction f).counit.app A) (𝟙 ((pullbackComplex f).obj B))
          (sheafTensor X.sheaf) (ComplexShape.up ℤ)) =
      DerivedCategory.Q.map
          ((pullbackComplex f).map (complexProjectionFormulaIso f hf A B).hom) ≫
        DerivedCategory.Q.map ((complexAdjunction f).counit.app
          (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B))) :=
  map_comp_eq_map_comp DerivedCategory.Q
    (pullbackTensorComplexNatIso_hom_app_comp_mapBifunctorMap f A B
      (complexProjectionFormulaIso f hf A B) (ι_complexProjectionFormulaIso_hom f hf A B))

/-! ### The corresponding morphisms -/

omit hf in
/-- The morphism `Rf_* A ⊗^L B ⟶ Rf_*(A ⊗^L Lf^* B)` given by complexes corresponds under
`Lf^* ⊣ Rf_*` to the isomorphism `Lf^*(Rf_* A ⊗^L B) ≅ Lf^* Rf_* A ⊗^L Lf^* B` followed by the
counit in the first factor. -/
private theorem map_derivedModel_comp_counit
    (Φ : ((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B ≅
        (pushforwardComplex f).obj
          (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)))
    (σ : (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).obj
        ((derivedPushforward f).obj (DerivedCategory.Q.obj A), DerivedCategory.Q.obj B) ⟶
      DerivedCategory.Q.obj (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B))
    (v : DerivedCategory.Q.obj (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)) ⟶
      (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).obj
        (DerivedCategory.Q.obj A, (derivedPullback f).obj (DerivedCategory.Q.obj B)))
    (hσ : σ ≫ ((canonicalDerivedTensorProduct Y.sheaf).comparisonRight
            ((pushforwardComplex f).obj A) B hB).inv ≫
          (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).map
            (pushforwardComparisonQ f A ×ₘ 𝟙 (DerivedCategory.Q.obj B)) =
      𝟙 ((Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf)).obj
        ((derivedPushforward f).obj (DerivedCategory.Q.obj A), DerivedCategory.Q.obj B)))
    (hmate : DerivedCategory.Q.map
          ((pullbackTensorComplexNatIso f).hom.app ((pushforwardComplex f).obj A, B)) ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap
          ((complexAdjunction f).counit.app A) (𝟙 ((pullbackComplex f).obj B))
          (sheafTensor X.sheaf) (ComplexShape.up ℤ)) =
      DerivedCategory.Q.map ((pullbackComplex f).map Φ.hom) ≫
        DerivedCategory.Q.map ((complexAdjunction f).counit.app
          (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B))))
    (hv : (canonicalDerivedTensorProduct X.sheaf).toTensor A ((pullbackComplex f).obj B) ≫ v =
      (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
        (𝟙 (DerivedCategory.Q.obj A) ×ₘ
          (@asIso _ _ _ _ _ (isIso_derivedPullbackNatTrans_app f B hB)).inv))
    (hcY : ((canonicalDerivedTensorProduct Y.sheaf).comparisonRight
          ((pushforwardComplex f).obj A) B hB).inv ≫
        (canonicalDerivedTensorProduct Y.sheaf).toTensor ((pushforwardComplex f).obj A) B =
      𝟙 (DerivedCategory.Q.obj
        (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B)))
    (hm : (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
          (DerivedCategory.Q.map ((complexAdjunction f).counit.app A) ×ₘ
            𝟙 (DerivedCategory.Q.obj ((pullbackComplex f).obj B))) ≫
        (canonicalDerivedTensorProduct X.sheaf).toTensor A ((pullbackComplex f).obj B) =
      (canonicalDerivedTensorProduct X.sheaf).toTensor
          ((pullbackComplex f).obj ((pushforwardComplex f).obj A)) ((pullbackComplex f).obj B) ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap
          ((complexAdjunction f).counit.app A) (𝟙 ((pullbackComplex f).obj B))
          (sheafTensor X.sheaf) (ComplexShape.up ℤ)))
    (hFP0 : (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj ((pushforwardComplex f).obj A), DerivedCategory.Q.obj B) ≫
        (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app ((pushforwardComplex f).obj A) ×ₘ
              (derivedPullbackNatTrans f).app B) ≫
          (canonicalDerivedTensorProduct X.sheaf).toTensor
            ((pullbackComplex f).obj ((pushforwardComplex f).obj A))
            ((pullbackComplex f).obj B) =
      (derivedPullback f).map
          ((canonicalDerivedTensorProduct Y.sheaf).toTensor ((pushforwardComplex f).obj A) B) ≫
        (derivedPullbackNatTrans f).app
            (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B) ≫
          DerivedCategory.Q.map
            ((pullbackTensorComplexNatIso f).hom.app ((pushforwardComplex f).obj A, B))) :
    (derivedPullback f).map (σ ≫ DerivedCategory.Q.map Φ.hom ≫
          pushforwardComparisonQ f
              (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)) ≫
            (derivedPushforward f).map v) ≫
        (derivedAdjunction f).counit.app
          ((Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).obj
            (DerivedCategory.Q.obj A, (derivedPullback f).obj (DerivedCategory.Q.obj B))) =
      (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f).app
          ((derivedPushforward f).obj (DerivedCategory.Q.obj A), DerivedCategory.Q.obj B) ≫
        (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
          ((derivedAdjunction f).counit.app (DerivedCategory.Q.obj A) ×ₘ
            𝟙 ((derivedPullback f).obj (DerivedCategory.Q.obj B))) :=
  map_comp_counit_of_fac (derivedAdjunction f)
    (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf))
    (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf))
    (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f)
    (pA := pushforwardComparisonQ f A)
    (σ := σ)
    (cY := ((canonicalDerivedTensorProduct Y.sheaf).comparisonRight
      ((pushforwardComplex f).obj A) B hB).inv)
    (m := DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap
      ((complexAdjunction f).counit.app A) (𝟙 ((pullbackComplex f).obj B))
      (sheafTensor X.sheaf) (ComplexShape.up ℤ)))
    (v := v)
    (lT := (derivedPullbackNatTrans f).app
      (((tensorComplex Y.sheaf).obj ((pushforwardComplex f).obj A)).obj B))
    (th := DerivedCategory.Q.map
      ((pullbackTensorComplexNatIso f).hom.app ((pushforwardComplex f).obj A, B)))
    (qc := DerivedCategory.Q.map Φ.hom)
    (pN := pushforwardComparisonQ f
      (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B)))
    hσ
    (lhs_fac_geom f A B hB v hv hcY hm hFP0)
    (rhs_fac (derivedAdjunction f) _ _ _ _ _ _ _ _ _ hmate
      ((derivedPullbackNatTrans f).naturality Φ.hom)
      (derivedCounit_pushforwardComparisonQ f
        (((tensorComplex X.sheaf).obj A).obj ((pullbackComplex f).obj B))))

/-- Let `A` be a complex of `O_X`-modules and `B` a K-flat complex of `O_Y`-modules. The projection
formula morphism `Rf_* A ⊗^L B ⟶ Rf_*(A ⊗^L Lf^* B)` is the isomorphism `derivedModelIso`. -/
theorem projectionFormulaMap_eq_derivedModelIso :
    DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f
        (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) =
      (derivedModelIso f hf A B hB).hom := by
  rw [DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_eq]
  exact DCAG.AlgebraicGeometry.ProjectionFormula.eq_adjunctionTensorMap_of_map_comp_counit
    (derivedAdjunction f) _ _ _ _ _ _ (map_derivedModel_comp_counit f A B hB
      (complexProjectionFormulaIso f hf A B) (sourceModelIso f hf A B hB).inv
      (targetModelIso f A B hB).hom (sourceModelIso_inv_comp_comparisonRight_inv_comp f hf A B hB)
      (map_pullbackTensorComplexNatIso_hom_app_comp_map_mapBifunctorMap f hf A B)
      (by rw [(canonicalDerivedTensorProduct X.sheaf).toTensor_eq_comparisonRight A
          ((pullbackComplex f).obj B) (kFlat_modulePullback f B hB)]
          exact Iso.hom_inv_id_assoc _ _) (comparisonRight_inv_comp_toTensor f A B hB)
      (map_counit_comp_toTensor f A B) (derivedPullbackTensorIso_toTensor_comm_toTensor f A B))

/-- The projection formula morphism is an isomorphism at a complex `A` and a K-flat complex `B`. -/
theorem isIso_projectionFormulaMap_Q :
    IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f
      (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)) := by
  rw [projectionFormulaMap_eq_derivedModelIso f hf A B hB]
  exact (derivedModelIso f hf A B hB).isIso_hom

end DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes

/-! ### [Stacks, Tag 0B55] -/

namespace DCAG.Cohomology.DerivedProjectionFormula

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.AssociatedSheaf.hasModuleSheafify
  DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- Let `f : X ⟶ Y` be a morphism of ringed spaces that is a homeomorphism onto a closed subset.
Then `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for all `E` in `D(O_X)` and `K` in
`D(O_Y)`. See [Stacks, Tag 0B55]. -/
@[stacks 0B55 "for ringed spaces"]
theorem isIso_projectionFormulaMap_of_isClosedEmbedding
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base))
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    IsIso (projectionFormulaMap f E K) := by
  obtain ⟨B, g, hB, -, hg, -⟩ := DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution Y
    (DerivedCategory.Q.objPreimage K)
  have hgiso : IsIso (DerivedCategory.Q.map g) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).2 hg
  have eK : DerivedCategory.Q.obj B ≅ K :=
    asIso (DerivedCategory.Q.map g) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  rw [← isIso_projectionFormulaMap_congr_left f (DerivedCategory.Q.objObjPreimageIso E) K,
    ← isIso_projectionFormulaMap_congr_right f _ eK]
  exact DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes.isIso_projectionFormulaMap_Q
    f hf (DerivedCategory.Q.objPreimage E) B hB

end DCAG.Cohomology.DerivedProjectionFormula

end
