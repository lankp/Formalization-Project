/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/AffineProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison

/-!
# The morphism of the projection formula

## Main definitions

* `DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaMap`: the morphism `h_* G ⊗ H ⟶ h_* (G
  ⊗ h^* H)`.
* `DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaIso`: the isomorphism `h_* G ⊗ H ≅ h_*
  (G ⊗ h^* H)`, if `projectionFormulaMap` is an isomorphism.

## Main results

* `DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaMap_eq`: the morphism
  `projectionFormulaMap` is `adjunctionTensorMap` for the adjunction `h^* ⊣ h_*`.
* `DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaMap_natural`: the morphism `h_* G ⊗ H ⟶
  h_* (G ⊗ h^* H)` is natural in `G` and `H`.

## References

* [Stacks Project, Tag 01E6](https://stacks.math.columbia.edu/tag/01E6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped CategoryTheory.Prod
open DCAG.SheafOfModules.Tensor (sheafTensor)

namespace DCAG.AlgebraicGeometry.ProjectionFormula

open RingedSpaceModuleAdjunction

/-! ### The projection-formula map for a morphism of schemes -/

universe u

/-- The morphism `h_* G ⊗ H ⟶ h_* (G ⊗ h^* H)`. -/
def projectionFormulaMap {T S : Scheme.{u}} (h : T ⟶ S)
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    (H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)) :
    ((sheafTensor.{u, u, u, u, u}
      ⟨S.toRingedSpace.presheaf, S.toRingedSpace.IsSheaf⟩).obj
        ((modulePushforward h.toLRSHom.toShHom).obj G)).obj H ⟶
      (modulePushforward h.toLRSHom.toShHom).obj
        (((sheafTensor.{u, u, u, u, u}
          ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).obj G).obj
            ((modulePullback h.toLRSHom.toShHom).obj H)) :=
  (modulePullbackPushforwardAdjunction h.toLRSHom.toShHom).homEquiv _ _
    ((DCAG.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
        ((modulePushforward h.toLRSHom.toShHom).obj G, H) ≫
      ((sheafTensor.{u, u, u, u, u}
        ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).flip.obj
          ((modulePullback h.toLRSHom.toShHom).obj H)).map
        ((modulePullbackPushforwardAdjunction h.toLRSHom.toShHom).counit.app G))

/-- The morphism `projectionFormulaMap` is `adjunctionTensorMap` for the adjunction `h^* ⊣ h_*`. -/
lemma projectionFormulaMap_eq {T S : Scheme.{u}} (h : T ⟶ S)
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    (H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)) :
    projectionFormulaMap h G H =
      adjunctionTensorMap (modulePullbackPushforwardAdjunction h.toLRSHom.toShHom)
        ((Functor.uncurry.obj (sheafTensor.{u, u, u, u, u}
      ⟨S.toRingedSpace.presheaf, S.toRingedSpace.IsSheaf⟩)))
        ((Functor.uncurry.obj (sheafTensor.{u, u, u, u, u}
      ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩)))
        (DCAG.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom) G H := by
  unfold projectionFormulaMap adjunctionTensorMap
  apply congrArg ((modulePullbackPushforwardAdjunction h.toLRSHom.toShHom).homEquiv _ _)
  apply congrArg ((DCAG.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
    ((modulePushforward h.toLRSHom.toShHom).obj G, H) ≫ ·)
  exact (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
    ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩
    ((modulePullbackPushforwardAdjunction h.toLRSHom.toShHom).counit.app G)
    (𝟙 ((modulePullback h.toLRSHom.toShHom).obj H))).symm

/-- The morphism `h_* G ⊗ H ⟶ h_* (G ⊗ h^* H)` is natural in `G` and `H`. -/
@[reassoc]
lemma projectionFormulaMap_natural {T S : Scheme.{u}} (h : T ⟶ S)
    {G G' : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)}
    {H H' : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)}
    (g : G ⟶ G') (k : H ⟶ H') :
    ((Functor.uncurry.obj (sheafTensor.{u, u, u, u, u}
      ⟨S.toRingedSpace.presheaf, S.toRingedSpace.IsSheaf⟩)).map
        (X := ((modulePushforward h.toLRSHom.toShHom).obj G, H))
        (Y := ((modulePushforward h.toLRSHom.toShHom).obj G', H'))
        ((modulePushforward h.toLRSHom.toShHom).map g, k)) ≫
      projectionFormulaMap h G' H' =
    projectionFormulaMap h G H ≫
      (modulePushforward h.toLRSHom.toShHom).map
        ((Functor.uncurry.obj (sheafTensor.{u, u, u, u, u}
          ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩)).map
            (X := (G, (modulePullback h.toLRSHom.toShHom).obj H))
            (Y := (G', (modulePullback h.toLRSHom.toShHom).obj H'))
            (g, (modulePullback h.toLRSHom.toShHom).map k)) := by
  rw [projectionFormulaMap_eq, projectionFormulaMap_eq]
  exact adjunctionTensorMap_natural _ _ _ _ g k

/-! ### The projection formula as an isomorphism

Stacks 0FZE says that `projectionFormulaMap h G H` is invertible when `h` is affine and `G`
and `H` are quasi-coherent.  That is not proved here; the declarations below take
invertibility as a hypothesis, so that the isomorphism and its naturality are available as
soon as it is supplied. -/

/-- The isomorphism `h_* G ⊗ H ≅ h_* (G ⊗ h^* H)`, if `projectionFormulaMap` is an isomorphism. -/
def projectionFormulaIso {T S : Scheme.{u}} (h : T ⟶ S)
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    (H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace))
    [IsIso (projectionFormulaMap h G H)] :
    ((sheafTensor.{u, u, u, u, u}
      ⟨S.toRingedSpace.presheaf, S.toRingedSpace.IsSheaf⟩).obj
        ((modulePushforward h.toLRSHom.toShHom).obj G)).obj H ≅
      (modulePushforward h.toLRSHom.toShHom).obj
        (((sheafTensor.{u, u, u, u, u}
          ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).obj G).obj
            ((modulePullback h.toLRSHom.toShHom).obj H)) :=
  asIso (projectionFormulaMap h G H)

/-- The morphism of `projectionFormulaIso` is `projectionFormulaMap`. -/
@[simp]
lemma projectionFormulaIso_hom {T S : Scheme.{u}} (h : T ⟶ S)
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    (H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace))
    [IsIso (projectionFormulaMap h G H)] :
    (projectionFormulaIso h G H).hom = projectionFormulaMap h G H :=
  rfl

end DCAG.AlgebraicGeometry.ProjectionFormula
