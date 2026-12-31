/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/TotalTensorComplexAlongAComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorAlongAComposite

/-!
# The pullback of a total tensor product along a composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. The isomorphisms
`h^* Tot(K ⊗ L) ≅ Tot(h^* K ⊗ h^* L)` for complexes and `h = f`, `g` and `f ≫ g` are compatible with
the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*`.

## Main definitions

* `DCAG.PullbackTensorComposition.pullbackComplexCompIso`: the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*`
  on complexes.

## Main results

* `DCAG.TotalTensorComplexComposite.totalComplexComparison_comp`: the statement for total complexes
  of bifunctors.
* `DCAG.PullbackTensorComposition.pullbackTensorComplexIsoOfIsIso_comp`,
  `DCAG.PullbackTensorComposition.pullbackTensorComplexNatIso_comp`: the statement for total tensor
  products.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

universe u

/-! ### Total complexes of bifunctors and a composite of functors -/

namespace DCAG.TotalTensorComplexComposite

section Helpers

variable {C : Type*} [Category C]

/-- Cancelling an isomorphism in the image of a functor and an isomorphism, from the left. -/
private lemma map_comp_eq {C' : Type*} [Category C'] {A B : C} {D E : C'}
    (G : C ⥤ C') (a : A ≅ B) (b : G.obj B ≅ D) (m : D ⟶ E) (t : G.obj A ⟶ E)
    (h : m = b.inv ≫ G.map a.inv ≫ t) : G.map a.hom ≫ b.hom ≫ m = t := by
  rw [h, Iso.hom_inv_id_assoc, ← G.map_comp_assoc, a.hom_inv_id, G.map_id, Category.id_comp]

/-- The same cancellation, read as a description of the middle morphism. -/
private lemma eq_inv_comp_of_comp {C' : Type*} [Category C'] {A B : C} {D E : C'}
    (G : C ⥤ C') (a : A ≅ B) (b : G.obj B ≅ D) (m : D ⟶ E) (t : G.obj A ⟶ E)
    (h : G.map a.hom ≫ b.hom ≫ m = t) : m = b.inv ≫ G.map a.inv ≫ t := by
  rw [← h, ← G.map_comp_assoc, a.inv_hom_id, G.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

/-- A square describing a morphism through an isomorphism, transported to the inverse of that
isomorphism.  The isomorphism whose inverse appears is given as a two-sided pair rather than as
an `Iso`, because in use it is the degree-`n` component of an isomorphism of complexes. -/
private lemma inv_of_hom {A₁ A₂ B₁ B₂ : C} (eh : A₁ ⟶ A₂) (ei : A₂ ⟶ A₁)
    (hei : eh ≫ ei = 𝟙 A₁) (ε : B₁ ≅ B₂) (u : B₁ ⟶ A₁) (v : B₂ ⟶ A₂)
    (h : u ≫ eh = ε.hom ≫ v) : v ≫ ei = ε.inv ≫ u := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, hei, Category.comp_id]

end Helpers

section Abstract

variable {A₁ A₂ A₃ : Type*} [Category A₁] [Category A₂] [Category A₃]
  [Preadditive A₁] [Preadditive A₂] [Preadditive A₃]
  (F₁ : A₁ ⥤ A₁ ⥤ A₁) (F₂ : A₂ ⥤ A₂ ⥤ A₂) (F₃ : A₃ ⥤ A₃ ⥤ A₃)
  [F₁.PreservesZeroMorphisms] [∀ a, (F₁.obj a).PreservesZeroMorphisms]
  [F₂.PreservesZeroMorphisms] [∀ a, (F₂.obj a).PreservesZeroMorphisms]
  [F₃.PreservesZeroMorphisms] [∀ a, (F₃.obj a).PreservesZeroMorphisms]
  (Pg : A₁ ⥤ A₂) (Pf : A₂ ⥤ A₃) (Ph : A₁ ⥤ A₃)
  [Pg.Additive] [Pf.Additive] [Ph.Additive]
  (γ : Pg ⋙ Pf ≅ Ph)
  (εg : ∀ a b : A₁, Pg.obj ((F₁.obj a).obj b) ≅ (F₂.obj (Pg.obj a)).obj (Pg.obj b))
  (εf : ∀ a b : A₂, Pf.obj ((F₂.obj a).obj b) ≅ (F₃.obj (Pf.obj a)).obj (Pf.obj b))
  (εh : ∀ a b : A₁, Ph.obj ((F₁.obj a).obj b) ≅ (F₃.obj (Ph.obj a)).obj (Ph.obj b))
  (K L : CochainComplex A₁ ℤ)
  [HomologicalComplex.HasMapBifunctor K L F₁ (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F₂ (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor
    ((Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    ((Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) F₃ (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor ((Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    ((Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F₃ (ComplexShape.up ℤ)]

/-- Let `Pg`, `Pf` and `Ph` be additive functors with an isomorphism `γ : Pg ⋙ Pf ≅ Ph`, and let
`P(F(A, B)) ≅ F'(P A, P B)` be isomorphisms for each of them that are compatible with `γ`. Then the
induced isomorphisms of total complexes are compatible with `γ`. -/
lemma totalComplexComparison_comp
    (hε : ∀ a b : A₁,
      Pf.map (εg a b).hom ≫ (εf (Pg.obj a) (Pg.obj b)).hom ≫
          ((F₃.map (γ.hom.app a)).app (Pf.obj (Pg.obj b)) ≫
            (F₃.obj (Ph.obj a)).map (γ.hom.app b)) =
        γ.hom.app ((F₁.obj a).obj b) ≫ (εh a b).hom)
    (βg : (Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.mapBifunctor K L F₁ (ComplexShape.up ℤ)) ≅
        HomologicalComplex.mapBifunctor
          ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F₂ (ComplexShape.up ℤ))
    (βf : (Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.mapBifunctor
            ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F₂ (ComplexShape.up ℤ)) ≅
        HomologicalComplex.mapBifunctor
          ((Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
          ((Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) F₃ (ComplexShape.up ℤ))
    (βh : (Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.mapBifunctor K L F₁ (ComplexShape.up ℤ)) ≅
        HomologicalComplex.mapBifunctor
          ((Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F₃ (ComplexShape.up ℤ))
    (hg : ∀ (p q n : ℤ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (p, q) = n),
      Pg.map (HomologicalComplex.ιMapBifunctor K L F₁ (ComplexShape.up ℤ) p q n h) ≫
          βg.hom.f n =
        (εg (K.X p) (L.X q)).hom ≫
          HomologicalComplex.ιMapBifunctor
            ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F₂
            (ComplexShape.up ℤ) p q n h)
    (hf : ∀ (p q n : ℤ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (p, q) = n),
      Pf.map (HomologicalComplex.ιMapBifunctor
            ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F₂
            (ComplexShape.up ℤ) p q n h) ≫ βf.hom.f n =
        (εf (Pg.obj (K.X p)) (Pg.obj (L.X q))).hom ≫
          HomologicalComplex.ιMapBifunctor
            ((Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
            ((Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) F₃
            (ComplexShape.up ℤ) p q n h)
    (hh : ∀ (p q n : ℤ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (p, q) = n),
      Ph.map (HomologicalComplex.ιMapBifunctor K L F₁ (ComplexShape.up ℤ) p q n h) ≫
          βh.hom.f n =
        (εh (K.X p) (L.X q)).hom ≫
          HomologicalComplex.ιMapBifunctor
            ((Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            ((Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F₃
            (ComplexShape.up ℤ) p q n h)
    (δK : (Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
        (Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (δL : (Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) ⟶
        (Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
    (δT : (Pf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((Pg.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (HomologicalComplex.mapBifunctor K L F₁ (ComplexShape.up ℤ))) ⟶
        (Ph.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.mapBifunctor K L F₁ (ComplexShape.up ℤ)))
    (hδK : ∀ p : ℤ, δK.f p = γ.hom.app (K.X p))
    (hδL : ∀ q : ℤ, δL.f q = γ.hom.app (L.X q))
    (hδT : ∀ n : ℤ, δT.f n =
      γ.hom.app ((HomologicalComplex.mapBifunctor K L F₁ (ComplexShape.up ℤ)).X n)) :
    (Pf.mapHomologicalComplex (ComplexShape.up ℤ)).map βg.hom ≫ βf.hom ≫
        HomologicalComplex.mapBifunctorMap δK δL F₃ (ComplexShape.up ℤ) =
      δT ≫ βh.hom := by
  refine map_comp_eq (Pf.mapHomologicalComplex (ComplexShape.up ℤ)) βg βf _ _ ?_
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  have hβg : βg.hom.f n ≫ βg.inv.f n = 𝟙 _ :=
    congrArg (fun t ↦ HomologicalComplex.Hom.f t n) βg.hom_inv_id
  have hβf : βf.hom.f n ≫ βf.inv.f n = 𝟙 _ :=
    congrArg (fun t ↦ HomologicalComplex.Hom.f t n) βf.hom_inv_id
  have hgI := inv_of_hom (βg.hom.f n) (βg.inv.f n) hβg (εg (K.X p) (L.X q)) _ _ (hg p q n hpq)
  have hfI := inv_of_hom (βf.hom.f n) (βf.inv.f n) hβf
    (εf (Pg.obj (K.X p)) (Pg.obj (L.X q))) _ _ (hf p q n hpq)
  have hnat := γ.hom.naturality
    (HomologicalComplex.ιMapBifunctor K L F₁ (ComplexShape.up ℤ) p q n hpq)
  rw [Functor.comp_map] at hnat
  simp only [HomologicalComplex.comp_f]
  rw [HomologicalComplex.ι_mapBifunctorMap, Functor.mapHomologicalComplex_map_f]
  simp only [hδK, hδL, hδT]
  rw [reassoc_of% hfI, ← Pf.map_comp_assoc, hgI, Pf.map_comp_assoc, reassoc_of% hnat,
    hh p q n hpq]
  exact (reassoc_of% (eq_inv_comp_of_comp Pf (εg (K.X p) (L.X q))
    (εf (Pg.obj (K.X p)) (Pg.obj (L.X q))) _ _ (hε (K.X p) (L.X q)))) _

end Abstract

end DCAG.TotalTensorComplexComposite

/-! ### The isomorphism on a summand -/

namespace DCAG.Cohomology.DerivedPullbackTensor

attribute [local instance] modulePullback_preservesAntidiagonalCoproducts

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` is
`CategoryTheory.Functor.mapBifunctorTotalIso` for the tensor products and `f^*`. -/
private lemma pullbackTensorComplexIsoOfIsIso_eq_mapBifunctorTotalIso
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexIsoOfIsIso f K L =
      CategoryTheory.Functor.mapBifunctorTotalIso
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
        (DCAG.KFlat.modulePullback f) (DCAG.KFlat.modulePullback f)
        (DCAG.KFlat.modulePullback f) (comparisonAppIso f)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (fun {_ _} v B ↦ comparisonAppIso_naturality_left f v B)
        (fun A {_ _} w ↦ comparisonAppIso_naturality_right f A w) K L :=
  rfl

/-- On the summand of bidegree `(p, q)`, the isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` is
the isomorphism `f^*(K^p ⊗ L^q) ≅ f^* K^p ⊗ f^* L^q`. -/
lemma ι_pullbackTensorComplexIsoOfIsIso_hom
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (p q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    (DCAG.KFlat.modulePullback f).map
          (HomologicalComplex.ιMapBifunctor K L
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) (ComplexShape.up ℤ)
            p q n h) ≫
        (pullbackTensorComplexIsoOfIsIso f K L).hom.f n =
      (comparisonAppIso f (K.X p) (L.X q)).hom ≫
        HomologicalComplex.ιMapBifunctor ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf) (ComplexShape.up ℤ)
          p q n h := by
  rw [pullbackTensorComplexIsoOfIsIso_eq_mapBifunctorTotalIso f K L]
  refine CategoryTheory.Functor.ι_mapBifunctorTotalIso_hom _ _ _ _ _ _ _ _ ?_ ?_ K L p q n h

/-- The same on the inverse, which is the direction extensionality on the summands of the target
total complex applies to. -/
lemma ι_pullbackTensorComplexIsoOfIsIso_inv
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (p q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    HomologicalComplex.ιMapBifunctor ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf) (ComplexShape.up ℤ)
          p q n h ≫
        (pullbackTensorComplexIsoOfIsIso f K L).inv.f n =
      (comparisonAppIso f (K.X p) (L.X q)).inv ≫
        (DCAG.KFlat.modulePullback f).map
          (HomologicalComplex.ιMapBifunctor K L
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) (ComplexShape.up ℤ)
            p q n h) := by
  rw [pullbackTensorComplexIsoOfIsIso_eq_mapBifunctorTotalIso f K L]
  refine CategoryTheory.Functor.ι_mapBifunctorTotalIso_inv _ _ _ _ _ _ _ _ ?_ ?_ K L p q n h

/-- `pullbackTensorComplexNatIso_hom_app` on the inverse. -/
lemma pullbackTensorComplexNatIso_inv_app
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackTensorComplexNatIso f).inv.app (K, L) =
      (pullbackTensorComplexIsoOfIsIso f K L).inv :=
  rfl

end DCAG.Cohomology.DerivedPullbackTensor

/-! ### The compatibility with composition -/

namespace DCAG.PullbackTensorComposition

open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open DCAG.Cohomology.DerivedPullbackTensor

attribute [local instance] modulePullback_preservesAntidiagonalCoproducts

attribute [local implicit_reducible] structureSheafRing
  DCAG.SheafOfModules.Tensor.ringSheaf
  DCAG.KFlat.modulePullback TopCat.Presheaf.IsSheaf TopCat.Sheaf
  CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` of functors on complexes. -/
def pullbackComplexCompIso :
    pullbackComplex g ⋙ pullbackComplex f ≅ pullbackComplex (f ≫ g) :=
  Functor.mapHomologicalComplexCompIso
    (DCAG.DerivedPullback.Composition.modulePullbackComp f g) (ComplexShape.up ℤ)

/-- The composition law for pullback on complexes, in a single degree: it is the composition
law at the term of that degree. -/
lemma pullbackComplexCompIso_hom_app_f
    (M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (n : ℤ) :
    ((pullbackComplexCompIso f g).hom.app M).f n =
      (DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app (M.X n) :=
  rfl

/-- The isomorphisms `h^*(A ⊗ B) ≅ h^* A ⊗ h^* B` for sheaves of modules are compatible with
composition. -/
private lemma comparisonAppIso_comp
    (A B : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :
    (DCAG.KFlat.modulePullback f).map (comparisonAppIso g A B).hom ≫
        (comparisonAppIso f ((DCAG.KFlat.modulePullback g).obj A)
            ((DCAG.KFlat.modulePullback g).obj B)).hom ≫
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).map
                ((DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app A)).app
              ((DCAG.KFlat.modulePullback f).obj
                ((DCAG.KFlat.modulePullback g).obj B)) ≫
            ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
                ((DCAG.KFlat.modulePullback (f ≫ g)).obj A)).map
              ((DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app B)) =
      (DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).obj A).obj B) ≫
        (comparisonAppIso (f ≫ g) A B).hom := by
  simpa only [comparisonAppIso, comparisonNatTrans, asIso_hom,
    DCAG.KFlat.modulePullback_eq_modulePullback, pullbackFunctor,
    AlgebraicGeometry.SheafedSpace.sheaf, Functor.comp_obj,
    Functor.uncurry_obj_obj, Functor.uncurry_obj_map, Category.assoc] using
    (comparison_comp f g A B).symm

/-- For complexes `K` and `L` of `O_Z`-modules, the isomorphisms
`h^* Tot(K ⊗ L) ≅ Tot(h^* K ⊗ h^* L)` for `f`, `g` and `f ≫ g` are compatible with
`g^* ⋙ f^* ≅ (f ≫ g)^*`. -/
theorem pullbackTensorComplexIsoOfIsIso_comp
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (pullbackComplex f).map (pullbackTensorComplexIsoOfIsIso g K L).hom ≫
        (pullbackTensorComplexIsoOfIsIso f ((pullbackComplex g).obj K)
            ((pullbackComplex g).obj L)).hom ≫
          HomologicalComplex.mapBifunctorMap ((pullbackComplexCompIso f g).hom.app K)
            ((pullbackComplexCompIso f g).hom.app L)
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf) (ComplexShape.up ℤ) =
      (pullbackComplexCompIso f g).hom.app
          (HomologicalComplex.mapBifunctor K L
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)
            (ComplexShape.up ℤ)) ≫
        (pullbackTensorComplexIsoOfIsIso (f ≫ g) K L).hom :=
  DCAG.TotalTensorComplexComposite.totalComplexComparison_comp
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
    (DCAG.KFlat.modulePullback g) (DCAG.KFlat.modulePullback f)
    (DCAG.KFlat.modulePullback (f ≫ g))
    (DCAG.DerivedPullback.Composition.modulePullbackComp f g)
    (comparisonAppIso g) (comparisonAppIso f) (comparisonAppIso (f ≫ g)) K L
    (comparisonAppIso_comp f g)
    (pullbackTensorComplexIsoOfIsIso g K L)
    (pullbackTensorComplexIsoOfIsIso f ((pullbackComplex g).obj K)
      ((pullbackComplex g).obj L))
    (pullbackTensorComplexIsoOfIsIso (f ≫ g) K L)
    (ι_pullbackTensorComplexIsoOfIsIso_hom g K L)
    (ι_pullbackTensorComplexIsoOfIsIso_hom f ((pullbackComplex g).obj K)
      ((pullbackComplex g).obj L))
    (ι_pullbackTensorComplexIsoOfIsIso_hom (f ≫ g) K L)
    ((pullbackComplexCompIso f g).hom.app K) ((pullbackComplexCompIso f g).hom.app L)
    ((pullbackComplexCompIso f g).hom.app
      (HomologicalComplex.mapBifunctor K L
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf) (ComplexShape.up ℤ)))
    (pullbackComplexCompIso_hom_app_f f g K) (pullbackComplexCompIso_hom_app_f f g L)
    (pullbackComplexCompIso_hom_app_f f g
      (HomologicalComplex.mapBifunctor K L
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf) (ComplexShape.up ℤ)))

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)`, natural in `K` and `L`, is compatible
with composition of morphisms. -/
theorem pullbackTensorComplexNatIso_comp
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (pullbackComplex f).map ((pullbackTensorComplexNatIso g).hom.app (K, L)) ≫
        (pullbackTensorComplexNatIso f).hom.app
            ((pullbackComplex g).obj K, (pullbackComplex g).obj L) ≫
          HomologicalComplex.mapBifunctorMap ((pullbackComplexCompIso f g).hom.app K)
            ((pullbackComplexCompIso f g).hom.app L)
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf) (ComplexShape.up ℤ) =
      (pullbackComplexCompIso f g).hom.app
          (HomologicalComplex.mapBifunctor K L
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)
            (ComplexShape.up ℤ)) ≫
        (pullbackTensorComplexNatIso (f ≫ g)).hom.app (K, L) :=
  pullbackTensorComplexIsoOfIsIso_comp f g K L

end DCAG.PullbackTensorComposition

end
