/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPullbackComparisonCanonicalBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTensorComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangeMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonCanonical
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapSndBaseChange
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackRightUnitor

/-!
# The map of Stacks 0E5P under Tor independent base change

For a cartesian square of quasi-compact quasi-separated algebraic spaces with `X` and `Y'` Tor
independent over `Y`, and `K ∈ D_QCoh(𝒪_Y)`, the square

```
L(g')^*(Lf^*K ⊗^L a(𝒪_Y)) ⟶ L(g')^* a(K)
          |                         |
L(f')^*Lg^*K ⊗^L a'(𝒪_{Y'}) ⟶ a'(Lg^*K)
```

commutes; the horizontal arrows are the maps of Stacks 0E5P, the right one is the base change map
of Stacks 0E5D, and the left one is Stacks 07A4 for `g'`, the identification of the two iterated
pullbacks around the square, and Stacks 0E5D at `𝒪_Y` followed by `Lg^*𝒪_Y ≅ 𝒪_{Y'}`.

## Main results

* `AlgebraicGeometry.Space.quasicoherentDualityData_projectionFormulaMap_baseChange`: the hexagon
  of Stacks 0E48 on `D_QCoh`.

## References

* [Stacks Project, Tag 0E5R](https://stacks.math.columbia.edu/tag/0E5R)
* [Stacks Project, Tag 0E48](https://stacks.math.columbia.edu/tag/0E48)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Prod

universe u

namespace DCAG.AffineProjectionFormula

variable {S : Type*} {T : Type*} {S' : Type*} {T' : Type*}
  [Category S] [Category T] [Category S'] [Category T']
  {Lf : S ⥤ T} {Rf : T ⥤ S} {Lf' : S' ⥤ T'} {Rf' : T' ⥤ S'}
  {Lg : S ⥤ S'} {Lg' : T ⥤ T'} {Lc : S ⥤ T'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  (A : S ⥤ S ⥤ S) (A' : S' ⥤ S' ⥤ S') (B : T ⥤ T ⥤ T) (B' : T' ⥤ T' ⥤ T')
  (αf : Functor.uncurry.obj A ⋙ Lf ⟶ Lf.prod Lf ⋙ Functor.uncurry.obj B)
  (αf' : Functor.uncurry.obj A' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ Functor.uncurry.obj B')
  (αg : Functor.uncurry.obj A ⋙ Lg ⟶ Lg.prod Lg ⋙ Functor.uncurry.obj A')
  (αg' : Functor.uncurry.obj B ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ Functor.uncurry.obj B')

/-- `adjunctionTensorMapSnd_baseChange_square` for curried bifunctors. -/
theorem adjunctionTensorMapSnd_baseChange_square_curried (H : S) (G : T)
    (hsq : TensorComparisonCompatible eg ef (Functor.uncurry.obj A) (Functor.uncurry.obj A')
      (Functor.uncurry.obj B) (Functor.uncurry.obj B') αf αf' αg αg' H (Rf.obj G)) :
    αg.app (H, Rf.obj G) ≫
        (A'.obj (Lg.obj H)).map (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef G) ≫
          DCAG.ProjectionFormula.adjunctionTensorMapSnd adjf' (Functor.uncurry.obj A')
            (Functor.uncurry.obj B') αf' (Lg.obj H) (Lg'.obj G) =
      Lg.map (DCAG.ProjectionFormula.adjunctionTensorMapSnd adjf (Functor.uncurry.obj A)
          (Functor.uncurry.obj B) αf H G) ≫
        DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef ((B.obj (Lf.obj H)).obj G) ≫
          Rf'.map (αg'.app (Lf.obj H, G) ≫
            (B'.map (ef.hom.app H ≫ eg.inv.app H)).app (Lg'.obj G)) := by
  have h := adjunctionTensorMapSnd_baseChange_square adjf adjf' eg ef _ _ _ _ αf αf' αg αg' H G hsq
  simp only [Functor.uncurry_obj_map, Functor.prod_obj, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp, Category.comp_id, squareCompositeIso_inv_app] at h
  exact h

end DCAG.AffineProjectionFormula

namespace CategoryTheory.ObjectProperty

/-- An equation between two composites of three morphisms of a full subcategory holds as soon
as it holds for the underlying morphisms. -/
lemma comp₃_eq_comp₃_of_hom {C : Type*} [Category C] {P : ObjectProperty C}
    {X₁ X₂ X₃ X₄ Y₂ Y₃ : P.FullSubcategory} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄)
    (d : X₁ ⟶ Y₂) (e : Y₂ ⟶ Y₃) (f : Y₃ ⟶ X₄)
    {c' : X₃.obj ⟶ X₄.obj} {d' : X₁.obj ⟶ Y₂.obj} {f' : Y₃.obj ⟶ X₄.obj} (hc : c.hom = c')
    (hd : d.hom = d') (hf : f.hom = f')
    (h : a.hom ≫ b.hom ≫ c' = d' ≫ e.hom ≫ f') : a ≫ b ≫ c = d ≫ e ≫ f := by
  subst hc hd hf
  exact P.hom_ext h

end CategoryTheory.ObjectProperty

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### The hexagon of Stacks 0E48 on `D_QCoh` -/

section Hexagon

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS hZ Y'.1)

/-- **The hexagon of Stacks 0E48 on `D_QCoh`** for the projection formula maps of the data of
Stacks 0E5P along `f` and `f'` and the base change map of the square. -/
theorem quasicoherentDualityData_projectionFormulaMap_baseChange
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (quasicoherentDerivedPullbackTensorComparison g).app
          ((quasicoherentDualityData hZ f hXqc hXqs hYqs).pushforward.obj E, K) ≫
        ((quasicoherentDerivedTensor B S hS Y').obj
            ((quasicoherentDerivedModulePullback g).obj K)).map
          ((squareBaseChange hZ sq hXqc hXqs hYqs hY'qc hY'qs).app E) ≫
          (quasicoherentDualityData hZ f' (isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc)
            (isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs) hY'qs).projectionFormulaMap
            ((quasicoherentDerivedModulePullback g').obj E)
            ((quasicoherentDerivedModulePullback g).obj K) =
      (quasicoherentDerivedModulePullback g).map
          ((quasicoherentDualityData hZ f hXqc hXqs hYqs).projectionFormulaMap E K) ≫
        (squareBaseChange hZ sq hXqc hXqs hYqs hY'qc hY'qs).app
          (((quasicoherentDerivedTensor B S hS X).obj
            ((quasicoherentDerivedModulePullback f).obj K)).obj E) ≫
          (quasicoherentDualityData hZ f' (isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc)
            (isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs) hY'qs).pushforward.map
            ((quasicoherentDerivedPullbackTensorComparison g').app
                (E, (quasicoherentDerivedModulePullback f).obj K) ≫
              ((quasicoherentDerivedTensor B S hS X').map
                (ObjectProperty.homMk
                  ((smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
                    (smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj) :
                  (quasicoherentDerivedModulePullback g').obj
                      ((quasicoherentDerivedModulePullback f).obj K) ⟶
                    (quasicoherentDerivedModulePullback f').obj
                      ((quasicoherentDerivedModulePullback g).obj K))).app
                ((quasicoherentDerivedModulePullback g').obj E)) := by
  have h := DCAG.AffineProjectionFormula.adjunctionTensorMapSnd_baseChange_square_curried
    (smallEtaleDerivedModuleAdjunction B S hS f) (smallEtaleDerivedModuleAdjunction B S hS f')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
    (smallEtaleDerivedTensor B S hS Y) (smallEtaleDerivedTensor B S hS Y')
    (smallEtaleDerivedTensor B S hS X) (smallEtaleDerivedTensor B S hS X')
    (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedPullbackTensorIso f').hom
    (smallEtaleDerivedPullbackTensorIso g).hom (smallEtaleDerivedPullbackTensorIso g').hom
    K.obj E.obj
    (tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso f g f' g' sq.w K.obj _)
  have hf : ((quasicoherentDualityData hZ f'
      (isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc)
            (isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs) hY'qs).pushforward.map
      ((quasicoherentDerivedPullbackTensorComparison g').app
          (E, (quasicoherentDerivedModulePullback f).obj K) ≫
        ((quasicoherentDerivedTensor B S hS X').map
          (ObjectProperty.homMk
                  ((smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
                    (smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj) :
                  (quasicoherentDerivedModulePullback g').obj
                      ((quasicoherentDerivedModulePullback f).obj K) ⟶
                    (quasicoherentDerivedModulePullback f').obj
                      ((quasicoherentDerivedModulePullback g).obj K))).app
          ((quasicoherentDerivedModulePullback g').obj E))).hom =
      (derivedModulePushforward B S hS f').map
        (((quasicoherentDerivedPullbackTensorComparison g').app
          (E, (quasicoherentDerivedModulePullback f).obj K)).hom ≫
            ((smallEtaleDerivedTensor B S hS X').map
              ((smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
                (smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj)).app
              ((quasicoherentDerivedModulePullback g').obj E).obj) :=
    rfl
  exact ObjectProperty.comp₃_eq_comp₃_of_hom _ _ _ _ _ _
    (quasicoherentPullbackComparisonData_projectionFormulaMap_hom f' _ _ _ _)
    (congrArg (smallEtaleDerivedModulePullback B S hS g).map
      (quasicoherentPullbackComparisonData_projectionFormulaMap_hom f _ _ E K)) hf h

end Hexagon

end AlgebraicGeometry.Space

end
