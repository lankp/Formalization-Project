/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/Descent/AssociatedModuleColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Colimits of quasi-coherent modules on a scheme

## Main results

* `AlgebraicGeometry.BigFppfOver.hasColimitsOfShape_isQuasicoherent`: the category of quasi-coherent
  modules on a scheme has colimits.
* `AlgebraicGeometry.BigFppfOver.preservesColimitsOfShape_isQuasicoherent_ι`: the inclusion in the
  category of all modules preserves them.

## References

* [Stacks Project, Tag 01LA](https://stacks.math.columbia.edu/tag/01LA)
* [Stacks Project, Tag 06VE](https://stacks.math.columbia.edu/tag/06VE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uK vK u

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Shape

variable (K : Type uK) [Category.{vK} K]
  [∀ R : CommRingCat.{u}, HasColimitsOfShape K (ModuleCat.{u} R)]
  [HasColimitsOfShape K (SheafOfModules.{u} S.ringCatSheaf)]

/-- Colimits of quasi-coherent modules on a scheme are quasi-coherent. -/
private instance isClosedUnderColimitsOfShape_isQuasicoherent :
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).IsClosedUnderColimitsOfShape K :=
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape S

/-- The category of quasi-coherent modules on a scheme has colimits. -/
theorem hasColimitsOfShape_isQuasicoherent :
    HasColimitsOfShape K
      (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory := by
  exact Limits.hasColimitsOfShape_of_closedUnderColimits K _

/-- The inclusion of the quasi-coherent modules on a scheme in all modules preserves colimits. -/
theorem preservesColimitsOfShape_isQuasicoherent_ι :
    PreservesColimitsOfShape K (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι := by
  have : CreatesColimitsOfShape K (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι :=
    Limits.createsColimitsOfShapeFullSubcategoryInclusion K _
  infer_instance

end Shape

end AlgebraicGeometry.BigFppfOver
