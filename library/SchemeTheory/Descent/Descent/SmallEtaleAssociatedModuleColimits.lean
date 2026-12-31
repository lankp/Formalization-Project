/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/Descent/
SmallEtaleAssociatedModuleColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.RingedSite
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSite
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits

/-!
# Associated modules on the small étale site and colimits

For a quasi-coherent module `𝓕` on a scheme `S`, `𝓕^a` is its pullback to the small étale site of
`S`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.associatedModuleQcoh`: the functor `𝓕 ↦ 𝓕^a` on quasi-coherent
  modules.

## Main results

* `AlgebraicGeometry.SmallEtale.preservesColimitsOfShape_associatedModuleQcoh`: this functor
  preserves colimits.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03FH](https://stacks.math.columbia.edu/tag/03FH)
* [Stacks Project, Tag 06VE](https://stacks.math.columbia.edu/tag/06VE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uK vK u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor `associatedModule` with the source written as `SheafOfModules S.ringCatSheaf`, whose
category structure is the one of the inclusion of the quasi-coherent modules. -/
noncomputable abbrev associatedModuleOfSheaf :
    SheafOfModules.{u} S.ringCatSheaf ⥤ SheafOfModules.{u} (structureSheaf B S hS) :=
  associatedModule B S hS

/-- The functor `𝓕 ↦ 𝓕^a` on all modules preserves colimits of shape `K`. -/
theorem preservesColimitsOfShape_associatedModuleOfSheaf (K : Type uK)
    [Category.{vK} K] : PreservesColimitsOfShape K (associatedModuleOfSheaf B S hS) := by
  have h : PreservesColimitsOfShape K (associatedModule B S hS) := inferInstance
  exact h

/-- The functor `𝓕 ↦ 𝓕^a` from the quasi-coherent modules on `S` to the modules on the small étale
site of `S`. -/
noncomputable abbrev associatedModuleQcoh :
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory ⥤
      SheafOfModules.{u} (structureSheaf B S hS) :=
  (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι ⋙ associatedModuleOfSheaf B S hS

section Shape

variable (K : Type uK) [Category.{vK} K]
  [∀ R : CommRingCat.{u}, HasColimitsOfShape K (ModuleCat.{u} R)]
  [HasColimitsOfShape K (SheafOfModules.{u} S.ringCatSheaf)]

/-- The functor `𝓕 ↦ 𝓕^a` from the quasi-coherent modules on `S` to the modules on the small étale
site of `S` preserves colimits of shape `K`. -/
theorem preservesColimitsOfShape_associatedModuleQcoh :
    PreservesColimitsOfShape K (associatedModuleQcoh B S hS) := by
  have := BigFppfOver.preservesColimitsOfShape_isQuasicoherent_ι S K
  have := preservesColimitsOfShape_associatedModuleOfSheaf B S hS K
  exact Limits.comp_preservesColimitsOfShape
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι (associatedModuleOfSheaf B S hS)

end Shape

end AlgebraicGeometry.SmallEtale
