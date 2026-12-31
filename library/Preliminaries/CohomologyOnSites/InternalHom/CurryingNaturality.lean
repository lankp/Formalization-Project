/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CurryingIsomorphism
import Preliminaries.Tags.StacksAttribute

/-!
# Naturality of the currying isomorphism

Let `X` be a ringed site. The isomorphism `SheafHom(K, SheafHom(L, M)) ≅ SheafHom(Tot(K ⊗ L), M)` is
natural in the complexes `K`, `L`, `M` of `O`-modules.

## Main results

* `AlgebraicGeometry.RingedSite.tensorComplexMap_tensorComplexSection`: the morphism `Tot(k ⊗ l)`
  takes `x ⊗ y` to `k(x) ⊗ l(y)`.
* `AlgebraicGeometry.RingedSite.sheafHomTensorCurryIso_natural`: the isomorphism is natural.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u}) [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable {K K' L L' M M' :
  CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- `ι` composed with the induced map of total tensor complexes, at the `mapBifunctor`
spelling. -/
private lemma ι_mapBifunctorMap_comp (k : K' ⟶ K) (l : L' ⟶ L) (t r c : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (t, r) = c) :
    HomologicalComplex.ιMapBifunctor K' L' (sheafTensor X.O)
      (ComplexShape.up ℤ)
        t r c h ≫
      ((HomologicalComplex.mapBifunctorMap k (𝟙 L') (sheafTensor X.O)
          (ComplexShape.up ℤ)).f c ≫
        (HomologicalComplex.mapBifunctorMap (𝟙 K) l (sheafTensor X.O)
          (ComplexShape.up ℤ)).f c) =
    ((sheafTensor X.O).map (k.f t)).app (L'.X r) ≫
      ((sheafTensor X.O).obj (K.X t)).map (l.f r) ≫
        HomologicalComplex.ιMapBifunctor K L (sheafTensor X.O)
          (ComplexShape.up ℤ) t r c h := by
  simp only [HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The morphism `Tot(k ⊗ l)` on the summand of degree `(t, r)`. -/
lemma ι_tensorComplexMap (k : K' ⟶ K) (l : L' ⟶ L) (t r c : ℤ) (htr : t + r = c) :
    HomologicalComplex.ιMapBifunctor K' L' (sheafTensor X.O)
      (ComplexShape.up ℤ)
        t r c (by simpa using htr) ≫
      ((((tensorComplex X.O).map k).app L' ≫
        ((tensorComplex X.O).obj K).map l).f c) =
    ((sheafTensor X.O).map (k.f t)).app (L'.X r) ≫
      ((sheafTensor X.O).obj (K.X t)).map (l.f r) ≫
        HomologicalComplex.ιMapBifunctor K L (sheafTensor X.O)
          (ComplexShape.up ℤ) t r c (by simpa using htr) :=
  ι_mapBifunctorMap_comp X k l t r c (by simpa using htr)

/-- The morphism `Tot(k ⊗ l)` takes `x ⊗ y` to `k(x) ⊗ l(y)`. -/
lemma tensorComplexMap_tensorComplexSection (k : K' ⟶ K) (l : L' ⟶ L) (t r c : ℤ)
    (htr : t + r = c) {W : X.C} (k₀ : (K'.X t).val.obj (op W))
    (l₀ : (L'.X r).val.obj (op W)) :
    ((((tensorComplex X.O).map k).app L' ≫
        ((tensorComplex X.O).obj K).map l).f c).val.app (op W)
        (tensorComplexSection X t r c htr k₀ l₀) =
      tensorComplexSection X t r c htr ((k.f t).val.app (op W) k₀)
        ((l.f r).val.app (op W) l₀) := by
  have hA := DCAG.SheafOfModules.Tensor.unit_naturality_apply ((k.f t).val ▷ (L'.X r).val)
    (op W) (k₀ ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l₀)
  have hB := DCAG.SheafOfModules.Tensor.unit_naturality_apply ((K.X t).val ◁ (l.f r).val)
    (op W)
    ((k.f t).val.app (op W) k₀ ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l₀)
  refine (congrArg (fun φ : ((sheafTensor X.O).obj (K'.X t)).obj (L'.X
    r) ⟶
      ((((tensorComplex X.O).obj K).obj L).X c) ↦ φ.val.app (op W)
      (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).unit.app
        ((K'.X t).val ⊗ (L'.X r).val)).app (op W)
          (k₀ ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l₀)))
    (ι_tensorComplexMap X k l t r c htr)).trans ?_
  refine (congrArg (fun y : (((sheafTensor X.O).obj (K.X t)).obj (L'.X
    r)).val.obj
      (op W) ↦ (HomologicalComplex.ιMapBifunctor K L (sheafTensor X.O)
        (ComplexShape.up ℤ) t r c (by simpa using htr)).val.app (op W)
        ((((sheafTensor X.O).obj (K.X t)).map (l.f r)).val.app (op W)
          y)) hA).trans ?_
  exact congrArg (fun y : (((sheafTensor X.O).obj (K.X t)).obj (L.X
    r)).val.obj
      (op W) ↦ (HomologicalComplex.ιMapBifunctor K L (sheafTensor X.O)
        (ComplexShape.up ℤ) t r c (by simpa using htr)).val.app (op W) y) hB

/-- The isomorphism `SheafHom(K, SheafHom(L, M)) ≅ SheafHom(Tot(K ⊗ L), M)` is natural in `K`, `L`
and `M`. -/
lemma sheafHomTensorCurryIso_natural (k : K' ⟶ K) (l : L' ⟶ L) (m : M ⟶ M') :
    homMap X k (homMap X l m) ≫ (sheafHomTensorCurryIso X K' L' M').hom =
      (sheafHomTensorCurryIso X K L M).hom ≫
        homMap X (((tensorComplex X.O).map k).app L' ≫
          ((tensorComplex X.O).obj K).map l) m := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ sheafOfModules_hom_ext_apply fun ⟨V⟩ a ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, comp_val_app_apply,
    comp_val_app_apply, sheafHomTensorCurryIso_hom_f, sheafHomTensorCurryIso_hom_f,
    curryHom_app, curryHom_app]
  refine homSection_tensor_ext X V fun c d hcd t r htr W g k₀ l₀ ↦ ?_
  rw [applyHomSectionOver_curryFun, applyHomSectionOver_homMap,
    tensorComplexMap_tensorComplexSection, applyHomSectionOver_curryFun,
    ← curryRule_degree X V (((homMap X k (homMap X l m)).f n).val.app (op V) a) t r d (t + n)
      rfl (by lia) g k₀ l₀,
    applyHomSectionOver_homMap, applyHomSection_homMap,
    curryRule_degree X V a t r d (t + n) rfl (by lia) g ((k.f t).val.app (op W) k₀)
      ((l.f r).val.app (op W) l₀)]

end AlgebraicGeometry.RingedSite
end
