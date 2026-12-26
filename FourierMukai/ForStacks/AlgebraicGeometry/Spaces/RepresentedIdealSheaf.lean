/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposUnitStructureMap
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SubmoduleKer
public import StacksFrontier.AlgebraicGeometry.Spaces.KernelIdealSheafIsoInvariance
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiDefiningIdeal

/-!
# The ideal sheaf of a closed immersion of schemes on the represented algebraic spaces

For a morphism `f : X ⟶ Y` of algebraic spaces the kernel of the structure map `𝒪_Y ⟶ f_*𝒪_X` is
AxiomMath's kernel ideal sheaf. If `f` is represented by a closed immersion `j` of schemes, this
kernel is the module associated with the ideal sheaf of `j`.

## Main definitions

* `AlgebraicGeometry.Space.representedAssociatedModuleIdealSheafIsoKernel`: the isomorphism of the
  module associated with the ideal sheaf of `j` and the kernel of the structure map.

## Main results

* `AlgebraicGeometry.Space.ker_unitStructureMap`: the kernel of the structure map.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)

## Tags

ideal sheaf, closed immersion, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
/-- The kernel of the structure map `𝒪_Y ⟶ f_*𝒪_X` of a morphism `f` of algebraic spaces, as a
submodule of `𝒪_Y`, is AxiomMath's kernel ideal sheaf of `f`. -/
theorem ker_unitStructureMap (f : X ⟶ Y) :
    SheafOfModules.Submodule.ker
        (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS f)) =
      kernelIdealSheaf B S hS f := by
  ext U x
  have h : PresheafOfModules.Hom.app
      (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS f)).val U x =
        ((structureSharp B S hS f).hom.app U).hom x :=
    (Stacks.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit_val_app _ U x).trans
      (congrArg (fun φ ↦ (φ.hom.app U).hom x) (map_structureSharpCommRing B S hS f))
  exact ⟨fun hx ↦ h.symm.trans hx, fun hx ↦ h.trans hx⟩

/-- The module associated with the ideal sheaf of a closed immersion `j` of schemes is the kernel of
the structure map `𝒪_V ⟶ j_*𝒪_R` on the algebraic spaces that the schemes represent. -/
def representedAssociatedModuleIdealSheafIsoKernel {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    (representedAssociatedModule B S hS V (isAlgebraicSpace_yoneda B S hS V)).obj
        (Stacks.ClosedImmersion.idealSheaf
          ((BigFppfOver.toScheme B S hS).map j).toLRSHom.toShHom) ≅
      kernel (RingedToposHom.unitStructureMap
        (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS j))) :=
  representedAssociatedModuleIdealSheafIso B S hS V j hj ≪≫
    eqToIso (congrArg SheafOfModules.Submodule.toSheafOfModules
      ((ker_unitStructureMap _).trans (kernelIdealSheaf_representedSpaceMap B S hS j hj)).symm) ≪≫
    SheafOfModules.Submodule.kerIsoKernel _

end AlgebraicGeometry.Space
