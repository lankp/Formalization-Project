/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/GradedSectionRingMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjShared.RelevantCover
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.SheavesOfModules.SectionRingGeometric.UnitScalar
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjRatios
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Graded ring maps into the section ring

## Main definitions

* `DCAG.AlgebraicGeometry.GradedSectionRingMap.degreeZeroHom`: the ring map onto the degree-zero
  part of `Γ_*(Y, L)`.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.GradedSections (powSections sectionRing mul mulMap powCongr)
open DCAG.SectionProduct (globalSection)

open scoped DirectSum

universe u w

namespace DCAG.AlgebraicGeometry.GradedSectionRingMap

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

attribute [local implicit_reducible] MonoidalCategory.tensorPow

variable {Y : Scheme.{u}} (L : Y.Modules) [DCAG.Ample.IsInvertibleModule Y L]

/-! ### The degree-zero part -/

/-- The scalar of the endomorphism of the unit attached to a function `r` is `r`. -/
private theorem unitScalar_unitScalarEquiv_symm (r : Γ(Y, ⊤)) :
    DCAG.SectionRingGeometric.unitScalar Y
      ((DCAG.SectionRingGeometric.unitScalarEquiv Y).symm r) = r :=
  (DCAG.SectionRingGeometric.unitScalarEquiv Y).apply_symm_apply r

/-- The ring map onto the degree-zero part of `Γ_*(Y, L)`. -/
def degreeZeroHom : Γ(Y, ⊤) →+* sectionRing L where
  toFun r := DirectSum.of (powSections L) 0 ((DCAG.SectionRingGeometric.unitScalarEquiv Y).symm r)
  map_zero' := by
    rw [show (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm 0 = 0 from
      (DCAG.SectionRingGeometric.unitScalarAddEquiv Y).symm.map_zero]
    exact map_zero _
  map_one' := by
    rw [show (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm 1 = 𝟙 (𝟙_ Y.Modules) from
      (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm_apply_eq.mpr
        (DCAG.SectionRingGeometric.unitScalar_id Y).symm]
    exact DirectSum.of_zero_one (powSections L)
  map_add' r r' := by
    rw [show (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm (r + r')
        = (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm r
          + (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm r' from
      (DCAG.SectionRingGeometric.unitScalarAddEquiv Y).symm.map_add r r']
    exact map_add _ _ _
  map_mul' r r' := by
    have hcomp : (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm (r * r')
        = (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm r'
          ≫ (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm r := by
      refine (DCAG.SectionRingGeometric.unitScalarEquiv Y).symm_apply_eq.mpr ?_
      rw [DCAG.SectionRingGeometric.unitScalarEquiv_apply,
        DCAG.SectionRingGeometric.unitScalar_comp, unitScalar_unitScalarEquiv_symm,
        unitScalar_unitScalarEquiv_symm, mul_comm]
    rw [hcomp]
    exact (DCAG.SectionProduct.of_mul_of L 0 0 _ _).symm

omit [DCAG.Ample.IsInvertibleModule Y L] in
/-- The value of `degreeZeroHom` at a function `r` is the degree-zero element given by the
endomorphism of the monoidal unit corresponding to `r`. -/
@[simp] theorem degreeZeroHom_apply (r : Γ(Y, ⊤)) :
    degreeZeroHom L r
      = DirectSum.of (powSections L) 0
        ((DCAG.SectionRingGeometric.unitScalarEquiv Y).symm r) :=
  rfl

end DCAG.AlgebraicGeometry.GradedSectionRingMap

end
