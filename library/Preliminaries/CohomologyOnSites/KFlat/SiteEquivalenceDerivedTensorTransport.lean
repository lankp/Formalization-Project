/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/SiteEquivalenceDerivedTensorTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransportCommRing
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafOverSlice
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransportEquivalence

/-!
# The tensor product along an equivalence of ringed sites

Let `e : C' ≌ C` be an equivalence of sites and `O` a sheaf of commutative rings on `C`. The
reindexing `Φ` of sheaves of modules along `e` commutes with the tensor product, naturally in both
variables. The universes of the two sites and of the sections are independent.

## Main definitions

* `DCAG.SheafOfModules.SiteEquivalenceDerivedTensor.reindexMod`: the equivalence of the categories
  of sheaves of modules induced by `e`.

## Main results

* `DCAG.SheafOfModules.SiteEquivalenceDerivedTensor.reindexTensorIso_naturality_left` and
  `reindexTensorIso_naturality_right`: the isomorphism `Φ(M ⊗ N) ≅ Φ M ⊗ Φ N` is natural.

## Implementation notes

`reindexMod` is `DCAG.SheafOfModules.reindexEquivalence`. Its two categories are written as the
tensor product writes them, so that instances are found.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v' u' v u

namespace DCAG.SheafOfModules.SiteEquivalenceDerivedTensor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {J : GrothendieckTopology C} (J' : GrothendieckTopology C')
  (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  [e.functor.IsCocontinuous J' J]
  (O : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The equivalence between the categories of sheaves of modules on the two sites induced by an
equivalence of sites, with both categories written with `Tensor.ringSheaf`. -/
abbrev reindexMod : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O) ≌
    SheafOfModules.{w} (Tensor.ringSheaf.{u', v', w} (reindexCommRingGeneral J' e O)) :=
  reindexEquivalence.{w, w, u, v, u', v'} e (Tensor.ringSheaf.{u, v, w} O)

/-- The functor of the reindexing equivalence is additive. -/
instance reindexMod_functor_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (reindexMod J' e O).functor where
  map_add := by intros; rfl

/-- The inverse of the reindexing equivalence is additive. -/
instance reindexMod_inverse_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (reindexMod J' e O).inverse where
  map_add := by intros; rfl

/-- The isomorphism `Φ(M ⊗ N) ≅ Φ M ⊗ Φ N` for the reindexing `Φ`. -/
private abbrev tensorIso (M N : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)) :
    (reindexMod J' e O).functor.obj (((Tensor.sheafTensor.{u, v, w} O).obj M).obj N) ≅
      ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj
        ((reindexMod J' e O).functor.obj M)).obj ((reindexMod J' e O).functor.obj N) :=
  TensorPower.whiskerTensorSheafIso (J' := J') O.obj (Tensor.ringSheaf.{u, v, w} O).property
    e.functor M N

/-- The isomorphism `Φ(M ⊗ N) ≅ Φ M ⊗ Φ N` for the reindexing `Φ` is natural in both variables. -/
private theorem reindexTensorIso_naturality
    {A A' B B' : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)} (f : A ⟶ A') (g : B ⟶ B') :
    (reindexMod J' e O).functor.map (((Tensor.sheafTensor.{u, v, w} O).map f).app B ≫
          ((Tensor.sheafTensor.{u, v, w} O).obj A').map g) ≫
        (tensorIso J' e O A' B').hom =
      (tensorIso J' e O A B).hom ≫
        ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).map
            ((reindexMod J' e O).functor.map f)).app ((reindexMod J' e O).functor.obj B) ≫
          ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj
            ((reindexMod J' e O).functor.obj A')).map ((reindexMod J' e O).functor.map g) :=
  TensorPower.whiskerTensorSheafIso_naturality (J' := J') O.obj
    (Tensor.ringSheaf.{u, v, w} O).property e.functor f g

/-- The isomorphism `Φ(M ⊗ N) ≅ Φ M ⊗ Φ N` for the reindexing `Φ` is natural in `M`. -/
theorem reindexTensorIso_naturality_left
    {A A' : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)} (f : A ⟶ A')
    (N : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)) :
    (reindexMod J' e O).functor.map (((Tensor.sheafTensor.{u, v, w} O).map f).app N) ≫
        (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
          (Tensor.ringSheaf.{u, v, w} O).property e.functor A' N).hom =
      (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
          (Tensor.ringSheaf.{u, v, w} O).property e.functor A N).hom ≫
        ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).map
          ((reindexMod J' e O).functor.map f)).app ((reindexMod J' e O).functor.obj N) := by
  have h := reindexTensorIso_naturality J' e O f (𝟙 N)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- The isomorphism `Φ(M ⊗ N) ≅ Φ M ⊗ Φ N` for the reindexing `Φ` is natural in `N`. -/
theorem reindexTensorIso_naturality_right
    (M : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O))
    {B B' : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)} (g : B ⟶ B') :
    (reindexMod J' e O).functor.map (((Tensor.sheafTensor.{u, v, w} O).obj M).map g) ≫
        (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
          (Tensor.ringSheaf.{u, v, w} O).property e.functor M B').hom =
      (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
          (Tensor.ringSheaf.{u, v, w} O).property e.functor M B).hom ≫
        ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj
          ((reindexMod J' e O).functor.obj M)).map
            ((reindexMod J' e O).functor.map g) := by
  have h := reindexTensorIso_naturality J' e O (𝟙 M) g
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

end DCAG.SheafOfModules.SiteEquivalenceDerivedTensor

end
