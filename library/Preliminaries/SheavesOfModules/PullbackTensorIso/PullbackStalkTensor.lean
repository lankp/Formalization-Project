/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensorIso/PullbackStalkTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.PullbackTensorIso.Basic
public import Preliminaries.SheavesOfModules.PullbackTensorIso.StalkRingComparison

/-!
# The stalk of an inverse image as a tensor product

## Main definitions

* `DCAG.PullbackTensorIso.stalkExtendScalars`: the functor `N ↦ 𝒪_{X, x} ⊗_{𝒪_{Y, f x}} N`.
* `DCAG.PullbackTensorIso.stalkExtendScalarsAdj`: the functor `stalkExtendScalars f x` is left
  adjoint to restriction of scalars.
* `DCAG.PullbackTensorIso.pullbackStalkTensorIso`: the isomorphism `(f^* A)_x ≅ 𝒪_{X, x} ⊗_{𝒪_{Y, f
  x}} A_{f x}`, natural in `A`.

## Main results

* `DCAG.PullbackTensorIso.pullbackStalkTensorIso_inv_app_unit`: the inverse of
  `pullbackStalkTensorIso` sends `1 ⊗ a_{f x}` to the germ of the inverse image of the section `a`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped TensorProduct

universe u

namespace DCAG.PullbackTensorIso

open RingedSpaceModuleAdjunction DCAG.ModuleSkyscraper

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)

/-- The homomorphism of stalks `𝒪_{Y, f x} → 𝒪_{X, x}`, taken in commutative rings. -/
def commStalkRingMap :
    DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y (f.hom.base x) →+*
      DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x :=
  (stalkRingEquiv X x).symm.toRingHom.comp
    ((ringedSpaceStalkRingMap f x).hom.comp (stalkRingEquiv Y (f.hom.base x)).toRingHom)

/-- The stalk `𝒪_{X, x}` as a module over `𝒪_{Y, f x}`. -/
abbrev commStalkModule : Module (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y
  (f.hom.base x))
    (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x) :=
  (commStalkRingMap f x).toModule

attribute [local instance] commStalkModule

/-- The homomorphism of stalks in rings is `commStalkRingMap` between the isomorphisms
`stalkRingEquiv`. -/
lemma ringedSpaceStalkRingMap_eq :
    (ringedSpaceStalkRingMap f x).hom =
      ((stalkRingEquiv X x).toRingHom.comp (commStalkRingMap f x)).comp
        (stalkRingEquiv Y (f.hom.base x)).symm.toRingHom :=
  RingHom.ext fun r ↦
    (((stalkRingEquiv X x).apply_symm_apply
          ((ringedSpaceStalkRingMap f x).hom (stalkRingEquiv Y (f.hom.base x)
            ((stalkRingEquiv Y (f.hom.base x)).symm r)))).trans
      (congrArg (fun t ↦ (ringedSpaceStalkRingMap f x).hom t)
        ((stalkRingEquiv Y (f.hom.base x)).apply_symm_apply r))).symm

/-- The functor `N ↦ 𝒪_{X, x} ⊗_{𝒪_{Y, f x}} N`. -/
def stalkExtendScalars : ModuleCat.{u} (ringCatStalk Y (f.hom.base x)) ⥤
    ModuleCat.{u} (ringCatStalk X x) :=
  ModuleCat.restrictScalars (stalkRingEquiv Y (f.hom.base x)).toRingHom ⋙
    ModuleCat.extendScalars (commStalkRingMap f x) ⋙
      ModuleCat.restrictScalars (stalkRingEquiv X x).symm.toRingHom

/-- Restriction of scalars along the homomorphism of stalks in rings is that along
`commStalkRingMap` between the isomorphisms `stalkRingEquiv`. -/
def restrictStalkIso :
    ModuleCat.restrictScalars.{u} (ringedSpaceStalkRingMap f x).hom ≅
      ModuleCat.restrictScalars.{u} (stalkRingEquiv X x).toRingHom ⋙
        ModuleCat.restrictScalars (commStalkRingMap f x) ⋙
          ModuleCat.restrictScalars (stalkRingEquiv Y (f.hom.base x)).symm.toRingHom :=
  ModuleCat.restrictScalarsComp' _ _ _ (ringedSpaceStalkRingMap_eq f x) ≪≫
    Functor.isoWhiskerRight (ModuleCat.restrictScalarsComp' _ _ _ rfl) _

/-- The functor `stalkExtendScalars f x` is left adjoint to restriction of scalars. -/
def stalkExtendScalarsAdj : stalkExtendScalars f x ⊣
    ModuleCat.restrictScalars.{u} (ringedSpaceStalkRingMap f x).hom :=
  Adjunction.ofNatIsoRight
    (((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
          (stalkRingEquiv Y (f.hom.base x))).toAdjunction.comp
        (ModuleCat.extendRestrictScalarsAdj (commStalkRingMap f x))).comp
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (stalkRingEquiv X x)).symm.toAdjunction)
    (restrictStalkIso f x).symm

/-- The isomorphism `(f^* A)_x ≅ 𝒪_{X, x} ⊗_{𝒪_{Y, f x}} A_{f x}`, natural in `A`. -/
def pullbackStalkTensorIso :
    modulePullback f ⋙ AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X) x ≅
      AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing Y) (f.hom.base x) ⋙
        stalkExtendScalars f x :=
  ringedSpacePullbackStalkIso f x (stalkExtendScalarsAdj f x)

/-- The inverse of `pullbackStalkTensorIso` sends `1 ⊗ a_{f x}` to the germ of the inverse image of
the section `a`. -/
lemma pullbackStalkTensorIso_inv_app_unit
    (A : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)) (V : Opens Y.carrier)
    (hV : f.hom.base x ∈ V) (a : A.val.obj (op V)) :
    ((pullbackStalkTensorIso f x).inv.app A).hom
        ((stalkExtendScalarsAdj f x).unit.app (stalkMod (structureSheafRing Y) (f.hom.base x) A)
          (modGerm (structureSheafRing Y) (f.hom.base x) A V hV a)) =
      modGerm (structureSheafRing X) x ((DCAG.RingedSpace.pullbackFunctor f).obj A)
        ((opensMap f).obj V) hV (DCAG.RingedSpace.pullbackUnit f A (op V) a) :=
  ringedSpacePullbackStalkIso_inv_app_unit f x (stalkExtendScalarsAdj f x) A V hV a

end DCAG.PullbackTensorIso
