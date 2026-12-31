/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaUnit
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.LimitsOfSchemes.EilenbergWatts

/-!
# The projection formula for a free module

Let `h : T ⟶ S` be a morphism of schemes and `G` a sheaf of `𝒪_T`-modules.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjectionFormula.tensorPushforwardFunctor`: the source `H ↦ h_*G ⊗ H` of
  the projection formula, as a functor.
* `DCAG.AlgebraicGeometry.ProjectionFormula.pullbackTensorPushforwardFunctor`: the target
  `H ↦ h_*(G ⊗ h^*H)` of the projection formula, as a functor.
* `DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaNatTrans`: the map
  `h_*G ⊗ H ⟶ h_*(G ⊗ h^*H)` of the projection formula, as a natural transformation in `H`.

## Main results

* `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_isColimit_cofan`: let `h`
  be quasi-compact; if the map of the projection formula is an isomorphism for each member of a
  family of modules, then it is one for the coproduct.
* `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_free`: for a quasi-compact
  morphism `h`, the map of the projection formula is an isomorphism for every free module.

## References

* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.AlgebraicGeometry.ProjectionFormula

open RingedSpaceModuleAdjunction DCAG.SheafOfModules.TensorColimits

universe u

variable {T S : Scheme.{u}} (h : T ⟶ S)

/-- The source `H ↦ h_*G ⊗ H` of the projection formula, as a functor. -/
def tensorPushforwardFunctor (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) :
    SheafOfModules.{u} (structureSheafRing S.toRingedSpace) ⥤
      SheafOfModules.{u} (structureSheafRing S.toRingedSpace) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (J := (Opens.grothendieckTopology S.carrier))
    (S.toRingedSpace.sheaf)).obj ((modulePushforward h.toLRSHom.toShHom).obj G)

/-- The target `H ↦ h_*(G ⊗ h^*H)` of the projection formula, as a functor. -/
def pullbackTensorPushforwardFunctor (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) :
    SheafOfModules.{u} (structureSheafRing S.toRingedSpace) ⥤
      SheafOfModules.{u} (structureSheafRing S.toRingedSpace) :=
  modulePullback h.toLRSHom.toShHom ⋙
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (J := (Opens.grothendieckTopology T.carrier)) (T.toRingedSpace.sheaf)).obj G ⋙
      modulePushforward h.toLRSHom.toShHom

/-- The value of `tensorPushforwardFunctor h G` at `H` is `h_*G ⊗_{𝒪_S} H`. -/
@[simp]
lemma tensorPushforwardFunctor_obj (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    (H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)) :
    (tensorPushforwardFunctor h G).obj H =
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} S.toRingedSpace.sheaf).obj
        (((modulePushforward h.toLRSHom.toShHom).obj G))).obj (H)) :=
  rfl

/-- The value of `pullbackTensorPushforwardFunctor h G` at `H` is `h_*(G ⊗_{𝒪_T} h^*H)`. -/
@[simp]
lemma pullbackTensorPushforwardFunctor_obj
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    (H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)) :
    (pullbackTensorPushforwardFunctor h G).obj H =
      (modulePushforward h.toLRSHom.toShHom).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} T.toRingedSpace.sheaf).obj
          (G)).obj (((modulePullback h.toLRSHom.toShHom).obj H)))) :=
  rfl

/-- The functor `A ⊗ -` maps `k` to `𝟙 A ⊗ k`. -/
private lemma sheafTensor_obj_map_eq_uncurry_map (X : Scheme.{u})
    (A : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    {F F' : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)} (k : F ⟶ F') :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).obj A).map
        k =
      (Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf)).map
        (((𝟙 A), k) : (_, _) ⟶ (_, _)) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor_obj_map X.toRingedSpace.sheaf A k).trans
    (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.toRingedSpace.sheaf (𝟙 A) k).symm

/-- The image of `k : H ⟶ H'` under `tensorPushforwardFunctor h G` is `𝟙_{h_*G} ⊗ k`. -/
lemma tensorPushforwardFunctor_map (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    {H H' : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (k : H ⟶ H') :
    (tensorPushforwardFunctor h G).map k =
      ((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} S.toRingedSpace.sheaf)).map
        (((𝟙 ((modulePushforward h.toLRSHom.toShHom).obj G)), k) : (_, _) ⟶ (_, _))) :=
  sheafTensor_obj_map_eq_uncurry_map S _ k

/-- The image of `k : H ⟶ H'` under `pullbackTensorPushforwardFunctor h G` is
`h_*(𝟙 G ⊗ h^*k)`. -/
lemma pullbackTensorPushforwardFunctor_map
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    {H H' : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (k : H ⟶ H') :
    (pullbackTensorPushforwardFunctor h G).map k =
      (modulePushforward h.toLRSHom.toShHom).map
        (((Functor.uncurry.obj
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} T.toRingedSpace.sheaf)).map
          (((𝟙 G), ((modulePullback h.toLRSHom.toShHom).map k)) : (_, _) ⟶ (_, _)))) :=
  congrArg (modulePushforward h.toLRSHom.toShHom).map
    (sheafTensor_obj_map_eq_uncurry_map T G _)

/-- The map `h_*G ⊗ H ⟶ h_*(G ⊗ h^*H)` of the projection formula, as a natural transformation in
`H`. -/
def projectionFormulaNatTrans (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) :
    tensorPushforwardFunctor h G ⟶ pullbackTensorPushforwardFunctor h G where
  app H := projectionFormulaMap h G H
  naturality H H' k := by
    rw [tensorPushforwardFunctor_map, pullbackTensorPushforwardFunctor_map]
    have hn := projectionFormulaMap_natural h (𝟙 G) k
    rw [CategoryTheory.Functor.map_id] at hn
    exact hn

/-- The component of `projectionFormulaNatTrans h G` at `H` is `projectionFormulaMap h G H`. -/
@[simp]
lemma projectionFormulaNatTrans_app (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    (H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)) :
    (projectionFormulaNatTrans h G).app H = projectionFormulaMap h G H :=
  rfl

/-- The functor `H ↦ h_*G ⊗ H` preserves coproducts. -/
lemma preservesColimitsOfShape_tensorPushforwardFunctor
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) (ι : Type u) :
    PreservesColimitsOfShape (Discrete ι) (tensorPushforwardFunctor h G) :=
  (tensorLeft_preservesColimits (Opens.grothendieckTopology S.carrier) S.toRingedSpace.sheaf
    ((modulePushforward h.toLRSHom.toShHom).obj G)).preservesColimitsOfShape

/-- The direct image of modules along a quasi-compact morphism of schemes preserves coproducts. -/
lemma preservesColimitsOfShape_modulePushforward [QuasiCompact h] (ι : Type u) :
    PreservesColimitsOfShape (Discrete ι) (modulePushforward h.toLRSHom.toShHom) :=
  _root_.AlgebraicGeometry.preservesColimitsOfShape_discrete_pushforward h ι

/-- For a quasi-compact morphism `h`, the functor `H ↦ h_*(G ⊗ h^*H)` carries a colimit cocone of a
discrete diagram to a colimit cocone. -/
def isColimitMapCoconePullbackTensorPushforwardFunctor [QuasiCompact h]
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) {ι : Type u}
    {Z : Discrete ι ⥤ SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} {c : Cocone Z}
    (hc : IsColimit c) :
    IsColimit ((pullbackTensorPushforwardFunctor h G).mapCocone c) := by
  have hpull : PreservesColimitsOfShape (Discrete ι)
      (modulePullback h.toLRSHom.toShHom) :=
    ((modulePullbackPushforwardAdjunction
      h.toLRSHom.toShHom).leftAdjoint_preservesColimits).preservesColimitsOfShape
  have hten : PreservesColimitsOfShape (Discrete ι)
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (J := (Opens.grothendieckTopology T.carrier)) (T.toRingedSpace.sheaf)).obj G) :=
    (tensorLeft_preservesColimits (Opens.grothendieckTopology T.carrier)
      T.toRingedSpace.sheaf G).preservesColimitsOfShape
  have hpush := preservesColimitsOfShape_modulePushforward h ι
  exact (hpush.preservesColimit.preserves
    (hten.preservesColimit.preserves
      (hpull.preservesColimit.preserves hc).some).some).some

/-- Let `h` be quasi-compact. If the map of the projection formula is an isomorphism for each member
of a family of modules, then it is one for the coproduct. -/
lemma isIso_projectionFormulaMap_of_isColimit_cofan [QuasiCompact h]
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) {ι : Type u}
    {f : ι → SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (c : Cofan f)
    (hc : IsColimit c)
    (hf : ∀ i, IsIso (projectionFormulaMap h G (f i))) :
    IsIso (projectionFormulaMap h G c.pt) :=
  CategoryTheory.NatTrans.isIso_app_of_isColimit_cofan (projectionFormulaNatTrans h G) c
    ((preservesColimitsOfShape_tensorPushforwardFunctor h G
      ι).preservesColimit.preserves hc).some
    (isColimitMapCoconePullbackTensorPushforwardFunctor h G hc) hf

/-- For a quasi-compact morphism `h`, the map of the projection formula is an isomorphism for every
free module. -/
lemma isIso_projectionFormulaMap_free [QuasiCompact h]
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) {ι : Type u}
    (c : Cofan (fun _ : ι ↦ SheafOfModules.unit (structureSheafRing S.toRingedSpace)))
    (hc : IsColimit c) :
    IsIso (projectionFormulaMap h G c.pt) :=
  isIso_projectionFormulaMap_of_isColimit_cofan h G c hc fun _ ↦
    isIso_projectionFormulaMap_unit h G

end DCAG.AlgebraicGeometry.ProjectionFormula
