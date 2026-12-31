/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricStalkInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleStalkTensor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE

/-!
# The geometric stalks of an invertible module on an algebraic space

## Main results

* `AlgebraicGeometry.Space.module_invertible_moduleStalk`: the stalk of an invertible module at a
  geometric point is an invertible module.
* `AlgebraicGeometry.Space.nonempty_linearEquiv_geometricModuleStalk_of_isInvertibleModule`: it is
  free of rank one over the étale local ring.

## References

* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry.SheafOfModules

universe w v t u

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

/-- The stalk of a sheaf of commutative rings as a module over itself is the stalk of the rings. -/
noncomputable def unitModuleStalkIso :
    moduleStalk p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) ≅
      ModuleCat.of ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj)
        ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) :=
  (moduleStalkLargeIso p O (SheafOfModules.unit (commRingSheafToRingSheaf O))).symm ≪≫
    (unitModuleStalkLargeEquiv p O).toModuleIso

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The stalk of an invertible module at a geometric point is an invertible module over the stalk of
the structure sheaf. -/
theorem module_invertible_moduleStalk (X : AlgebraicSpaces B S hS)
    (x : GeometricPoint B S hS X.1) (L : Modules.{u, u} B S hS X.1 X.2)
    (hL : IsInvertibleModule X L) :
    Module.Invertible
      ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
        (smallEtaleRingedTopos B S hS X).O.obj)
      ↥(DCAG.moduleStalk (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O L) := by
  obtain ⟨N, ⟨e⟩⟩ :=
    (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit L).mp hL
  have hcomp := ((DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O).mapIso e).symm ≪≫
    geometricModuleStalkTensorIso B S hS X.1 X.2 (smallEtaleRingedTopos B S hS X).O x L N
  exact Module.Invertible.left (hcomp.symm ≪≫
    DCAG.unitModuleStalkIso (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O).toLinearEquiv

/-- The stalk of an invertible module at a geometric point, as a filtered colimit over the étale
neighbourhoods, is free of rank one over the stalk of the structure sheaf. -/
theorem nonempty_linearEquiv_moduleStalkLarge_of_isInvertibleModule
    (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)
    (L : Modules.{u, u} B S hS X.1 X.2) (hL : IsInvertibleModule X L) :
    Nonempty (↥(DCAG.moduleStalkLarge (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O L) ≃ₗ[
        ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
          (smallEtaleRingedTopos B S hS X).O.obj)]
      ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
        (smallEtaleRingedTopos B S hS X).O.obj)) := by
  let : IsLocalRing ↥(etaleLocalRing B S hS X.1 x) :=
    isLocalRing_etaleLocalRing B S hS X.1 X.2 x
  let : IsLocalRing ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber
      (A := CommRingCat.{u})).obj (smallEtaleRingedTopos B S hS X).O.obj) :=
    (pointStalkRingEquiv B S hS X x).symm.isLocalRing
  have := module_invertible_moduleStalk B S hS X x L hL
  obtain ⟨g⟩ := DCAG.SheafOfModules.Invertible.nonempty_linearEquiv_of_module_invertible
    ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
      (smallEtaleRingedTopos B S hS X).O.obj)
    ↥(DCAG.moduleStalk (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O L)
  exact ⟨(DCAG.moduleStalkLargeLinearEquiv (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedTopos B S hS X).O L).trans g⟩

variable (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)
  (F : Modules.{u, u} B S hS X.1 X.2)
  (g : ↥(DCAG.moduleStalkLarge (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O F)
      ≃ₗ[↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
        (smallEtaleRingedTopos B S hS X).O.obj)]
      ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
        (smallEtaleRingedTopos B S hS X).O.obj))

/-- The bijection of the étale local ring with the geometric stalk of $F$, defined by a basis of the
stalk of $F$ over the stalk of the structure sheaf. -/
noncomputable def etaleLocalRingToGeometricModuleStalkAddEquiv :
    ↥(etaleLocalRing B S hS X.1 x) ≃+ ↥(geometricModuleStalk B S hS X x F) :=
  ((pointStalkRingEquiv B S hS X x).symm.toAddEquiv.trans g.symm.toAddEquiv).trans
    (geometricModuleStalkAddEquiv B S hS X x F)

/-- The value of this bijection. -/
theorem etaleLocalRingToGeometricModuleStalkAddEquiv_apply
    (a : ↥(etaleLocalRing B S hS X.1 x)) :
    etaleLocalRingToGeometricModuleStalkAddEquiv B S hS X x F g a =
      geometricModuleStalkAddEquiv B S hS X x F
        (g.symm ((pointStalkRingEquiv B S hS X x).symm a)) :=
  rfl

/-- This bijection is linear over the étale local ring. -/
theorem etaleLocalRingToGeometricModuleStalkAddEquiv_smul
    (a b : ↥(etaleLocalRing B S hS X.1 x)) :
    etaleLocalRingToGeometricModuleStalkAddEquiv B S hS X x F g (a • b) =
      a • etaleLocalRingToGeometricModuleStalkAddEquiv B S hS X x F g b := by
  refine Eq.trans
    (etaleLocalRingToGeometricModuleStalkAddEquiv_apply B S hS X x F g (a • b)) ?_
  refine Eq.trans ?_ (congrArg (fun w ↦ a • w)
    (etaleLocalRingToGeometricModuleStalkAddEquiv_apply B S hS X x F g b)).symm
  refine Eq.trans (congrArg (fun r ↦ geometricModuleStalkAddEquiv B S hS X x F (g.symm r))
    (map_mul (pointStalkRingEquiv B S hS X x).symm a b)) ?_
  refine Eq.trans (congrArg (geometricModuleStalkAddEquiv B S hS X x F)
    (map_smul g.symm ((pointStalkRingEquiv B S hS X x).symm a)
      ((pointStalkRingEquiv B S hS X x).symm b))) ?_
  refine Eq.trans (geometricModuleStalkAddEquiv_smul B S hS X x F
    ((pointStalkRingEquiv B S hS X x).symm a) _) ?_
  exact congrArg (fun c ↦ c • geometricModuleStalkAddEquiv B S hS X x F
      (g.symm ((pointStalkRingEquiv B S hS X x).symm b)))
    ((pointStalkRingEquiv B S hS X x).apply_symm_apply a)

/-- The geometric stalk of an invertible module is free of rank one over the étale local ring. -/
theorem nonempty_linearEquiv_geometricModuleStalk_of_isInvertibleModule
    (L : Modules.{u, u} B S hS X.1 X.2) (hL : IsInvertibleModule X L) :
    Nonempty (↥(geometricModuleStalk B S hS X x L) ≃ₗ[↥(etaleLocalRing B S hS X.1 x)]
      ↥(etaleLocalRing B S hS X.1 x)) := by
  obtain ⟨h⟩ := nonempty_linearEquiv_moduleStalkLarge_of_isInvertibleModule B S hS X x L hL
  exact ⟨((etaleLocalRingToGeometricModuleStalkAddEquiv B S hS X x L h).toLinearEquiv
    (etaleLocalRingToGeometricModuleStalkAddEquiv_smul B S hS X x L h)).symm⟩

end AlgebraicGeometry.Space
