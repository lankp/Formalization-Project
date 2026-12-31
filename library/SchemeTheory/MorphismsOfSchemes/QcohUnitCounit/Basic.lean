/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohUnitCounit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.QcohLimits.RestrictScalars

/-!
# The unit and the counit at the structure sheaf

Let `f : X ⟶ S` be a morphism of schemes. The unit of the adjunction between `f_* 𝒪_X`-modules and
`𝒪_X`-modules is an isomorphism at `f_* 𝒪_X`.

## Main results

* `DCAG.AlgebraicGeometry.QcohUnitCounit.isIso_unit_app_unit`: the unit is an isomorphism at `f_*
  𝒪_X`.
* `DCAG.AlgebraicGeometry.QcohUnitCounit.isIso_counit_app_pullbackModules`: if the unit is an
  isomorphism at `𝒢`, the counit is one at the image of `𝒢` under the left adjoint.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.QcohUnitCounit

open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohEquivalence

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The unit at `f_* 𝒪_X`, followed by the direct image of the morphism from the image of `f_* 𝒪_X`
under the left adjoint to `𝒪_X`, is the identity. -/
theorem unit_app_unit_comp :
    (pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit (pushforwardRing f.base X.ringCatSheaf)) ≫
      (pushforwardModules.{u} f.base X.ringCatSheaf).map
        (SheafOfModules.pullbackObjUnitToUnit (idPushforwardRing f)) = 𝟙 _ :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (idPushforwardRing f)

/-- The unit of the adjunction between `f_* 𝒪_X`-modules and `𝒪_X`-modules is an isomorphism at `f_*
𝒪_X`. -/
theorem isIso_unit_app_unit :
    IsIso ((pullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.unit (pushforwardRing f.base X.ringCatSheaf))) :=
  @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _
    (Functor.map_isIso (pushforwardModules.{u} f.base X.ringCatSheaf)
      (SheafOfModules.pullbackObjUnitToUnit (idPushforwardRing f)))
    (IsIso.id _) (unit_app_unit_comp f)

/-- If the unit is an isomorphism at `𝒢`, the counit is an isomorphism at the image of `𝒢` under the
left adjoint. -/
theorem isIso_counit_app_pullbackModules
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))
    (h : IsIso ((pullbackPushforwardAdjunction f).unit.app G)) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app ((pullbackModules f).obj G)) :=
  @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _
    (@Functor.map_isIso _ _ _ _ _ _ (pullbackModules f)
      ((pullbackPushforwardAdjunction f).unit.app G) h)
    (IsIso.id _)
    ((pullbackPushforwardAdjunction f).left_triangle_components G)

end DCAG.AlgebraicGeometry.QcohUnitCounit
