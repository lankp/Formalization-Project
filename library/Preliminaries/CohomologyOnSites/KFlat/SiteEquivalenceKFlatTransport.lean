/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/SiteEquivalenceKFlatTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.KFlat.SiteEquivalenceDerivedTensorTransport
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor

/-!
# Flatness and K-flatness along an equivalence of ringed sites

Let `e : C' ≌ C` be an equivalence of sites and `O` a sheaf of commutative rings on `C`. The
reindexing of sheaves of modules along `e` preserves flat modules and K-flat complexes.

## Main results

* `DCAG.SheafOfModules.SiteEquivalenceDerivedTensor.isFlat_reindexMod_functor_obj`: the reindexing
  preserves flatness.
* `DCAG.SheafOfModules.SiteEquivalenceDerivedTensor.kFlat_reindexMod_mapHomologicalComplex`: the
  reindexing preserves K-flatness.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v' u' v u

namespace CochainComplex.KFlatBifunctor

variable {A A' : Type*} [Category A] [Category A']
  (F : A ⥤ A ⥤ A) (F' : A' ⥤ A' ⥤ A') (e : A ≌ A')
  (ε : ∀ a b : A, e.functor.obj ((F.obj a).obj b) ≅
    (F'.obj (e.functor.obj a)).obj (e.functor.obj b))
  (hε₁ : ∀ {a a' : A} (f : a ⟶ a') (b : A),
    e.functor.map ((F.map f).app b) ≫ (ε a' b).hom =
      (ε a b).hom ≫ (F'.map (e.functor.map f)).app (e.functor.obj b))

include hε₁ in
/-- Let `e` be an equivalence of categories with `e F(a, b) ≅ F'(e a, e b)`, natural in `a`. If the
functor `F(-, M)` is exact, then so is `F'(-, e M)`. -/
theorem exactFunctor_flip_obj_of_equivalence (M : A) (hM : exactFunctor A A (F.flip.obj M)) :
    exactFunctor A' A' (F'.flip.obj (e.functor.obj M)) := by
  let iso : e.inverse ⋙ F.flip.obj M ⋙ e.functor ≅ F'.flip.obj (e.functor.obj M) :=
    NatIso.ofComponents (fun G ↦ ε (e.inverse.obj G) M ≪≫
      (F'.mapIso (e.counitIso.app G)).app (e.functor.obj M)) (by
      intro G G' g
      simp only [Functor.comp_map, Functor.flip_obj_map, Iso.trans_hom, Iso.app_hom,
        Functor.mapIso_hom]
      rw [← Category.assoc, hε₁, Category.assoc, Category.assoc, ← NatTrans.comp_app,
        ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp]
      congr 3
      exact e.counitIso.hom.naturality g)
  have hM' := (exactFunctor_iff _).1 hM
  have := hM'.1
  have := hM'.2
  have hcomp : exactFunctor _ _ (e.inverse ⋙ F.flip.obj M ⋙ e.functor) :=
    (exactFunctor_iff _).2 ⟨inferInstance, inferInstance⟩
  exact (exactFunctor _ _).prop_of_iso iso hcomp

end CochainComplex.KFlatBifunctor

namespace DCAG.SheafOfModules.SiteEquivalenceDerivedTensor

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {J : GrothendieckTopology C} (J' : GrothendieckTopology C')
  (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  [e.functor.IsCocontinuous J' J]
  (O : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The reindexing along an equivalence of ringed sites carries flat modules to flat modules. -/
theorem isFlat_reindexMod_functor_obj
    (M : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O))
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) M) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w, w} (O := reindexCommRingGeneral J' e O)
      ((reindexMod J' e O).functor.obj M) :=
  CochainComplex.KFlatBifunctor.exactFunctor_flip_obj_of_equivalence
    (Tensor.sheafTensor.{u, v, w} O)
    (Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)) (reindexMod J' e O)
    (TensorPower.whiskerTensorSheafIso (J' := J') O.obj (Tensor.ringSheaf.{u, v, w} O).property
      e.functor)
    (fun f N ↦ reindexTensorIso_naturality_left J' e O f N) M hM

/-- The reindexing along an equivalence of ringed sites carries K-flat complexes to K-flat
complexes. -/
theorem kFlat_reindexMod_mapHomologicalComplex
    [(Tensor.sheafTensor.{u, v, w} O).Additive]
    [∀ M, ((Tensor.sheafTensor.{u, v, w} O).obj M).Additive]
    [∀ (K L : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)) ℤ),
      HomologicalComplex.HasMapBifunctor K L (Tensor.sheafTensor.{u, v, w} O) (ComplexShape.up ℤ)]
    [(Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).Additive]
    [∀ M, ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj M).Additive]
    [∀ (K L : CochainComplex
        (SheafOfModules.{w} (Tensor.ringSheaf.{u', v', w} (reindexCommRingGeneral J' e O)))
        ℤ),
      HomologicalComplex.HasMapBifunctor K L
        (Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)) (ComplexShape.up ℤ)]
    (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, v, w} O) K) :
    CochainComplex.KFlatBifunctor.KFlat
      (Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O))
      (((reindexMod J' e O).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  CochainComplex.KFlatBifunctor.kFlat_map_of_equivalence (Tensor.sheafTensor.{u, v, w} O)
    (Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)) (reindexMod J' e O)
    (TensorPower.whiskerTensorSheafIso (J' := J') O.obj (Tensor.ringSheaf.{u, v, w} O).property
      e.functor)
    (fun f N ↦ reindexTensorIso_naturality_left J' e O f N)
    (fun M {_ _} g ↦ reindexTensorIso_naturality_right J' e O M g) K hK

end DCAG.SheafOfModules.SiteEquivalenceDerivedTensor

end
