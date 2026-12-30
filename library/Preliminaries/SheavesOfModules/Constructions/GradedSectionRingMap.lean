/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/GradedSectionRingMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SectionRingGeometric.UnitScalar
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjRatios
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# A graded ring map into the section ring is the datum of [Stacks, Tag 01N8]

Let `Y` be a scheme, `L` an invertible `𝒪_Y`-module and `A = ⨁_{n ≥ 0} 𝒜 n` a graded ring. The
existence half of [Stacks, Tag 01N8] takes as input a
`DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections`, the graded map
`A^{(d)} → Γ_*(Y, L)` written out degreewise. This file turns an honest ring map
`Φ : A → Γ_*(Y, L)` carrying `𝒜 n` into degree `n` into such a datum at Veronese weight `d = 1`,
and proves two facts about the degree-zero part of `Γ_*(Y, L)`: that it is the ring of functions
`Γ(Y, 𝒪_Y)`, and that multiplying a degree-one section by a degree-zero one is scaling it by the
corresponding function.

## Main definitions

* `DCAG.AlgebraicGeometry.GradedSectionRingMap.degreeZeroHom`: **the ring map
  `Γ(Y, 𝒪_Y) → Γ_*(Y, L)`** onto the degree-zero part.

## Implementation notes

**Why the degree index needs no transport.** The `n`-th component of a `VeroneseSections 𝒜 1 L`
is a map out of `𝒜 (n * 1)`, and `n * 1` is not `n`. No transport appears below because the
component is computed from the *underlying element* of `A`, which forgets the index: the value is
the degree-`n` piece of `Φ x` for `x ∈ A`, and the hypothesis `x ∈ 𝒜 (n * 1)` is converted to
`x ∈ 𝒜 n` by `mul_one` where it is used, as a statement about membership rather than about types.

**The product with a degree-zero element is a composite.** `DCAG.GradedSections.mul s t` is
`t ≫ mulMap s m` with `mulMap s m` the right-whiskering of `s` by `m` copies of `L`; whiskering a
degree-zero element is not a composite, but the *other* order is, `mulMap t 0` being `t` itself.
So `mul_degreeZero_one` goes through the commutativity `DCAG.GradedSections.mul_comm'`, whose
transport `powCongr` is the identity here because `0 + 1` and `1 + 0` are both `1`.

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

/-- **The ring map onto the degree-zero part of `Γ_*(Y, L)`.** The degree-zero tensor power is the
monoidal unit, so the degree-zero part is the ring of endomorphisms of the unit, which is
`Γ(Y, 𝒪_Y)` by `DCAG.SectionRingGeometric.unitScalarEquiv`. -/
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
