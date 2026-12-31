/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/AffineCreatesPullbacks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Fibre products of affine objects

Let `G : C ⥤ Scheme` preserve fibre products. Then the fibre product in `C` of objects with affine
image has affine image, because it goes to the fibre product of affine schemes over an affine
scheme.

## Main definitions

* `AlgebraicGeometry.affineCreatesPullbacks`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u' u

namespace AlgebraicGeometry

/-- If `G : C ⥤ Scheme` preserves fibre products, then the inclusion of the objects with affine
image creates them. -/
@[instance_reducible]
noncomputable def affineCreatesPullbacks
    {C : Type u'} [Category.{v, u'} C] [HasPullbacks C]
    (G : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan G] :
    CreatesLimitsOfShape WalkingCospan
      (ObjectProperty.ι (fun X : C ↦ IsAffine (G.obj X))) where
  CreatesLimit := fun {F} ↦ by
    let D := F ⋙ ObjectProperty.ι (fun X : C ↦ IsAffine (G.obj X))
    have : IsAffine (G.obj (D.obj .left)) := (F.obj .left).property
    have : IsAffine (G.obj (D.obj .right)) := (F.obj .right).property
    have : IsAffine (G.obj (D.obj .one)) := (F.obj .one).property
    let t := pullback.cone (D.map WalkingCospan.Hom.inl) (D.map WalkingCospan.Hom.inr)
    exact createsLimitFullSubcategoryInclusion' F
      ((IsLimit.postcomposeInvEquiv (diagramIsoCospan D) t).symm (limit.isLimit _)) (by
        let e := PreservesPullback.iso G (D.map WalkingCospan.Hom.inl)
          (D.map WalkingCospan.Hom.inr)
        exact @IsAffine.of_isIso _ _ e.hom e.isIso_hom inferInstance)

end AlgebraicGeometry
