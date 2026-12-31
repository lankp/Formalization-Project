/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealSheafSequence/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic

/-!
# The ideal sequence of a closed subscheme

For a closed subscheme `i : D ⟶ X` with ideal sheaf `ℐ_D` the sequence

`0 ⟶ ℐ_D ⟶ 𝒪_X ⟶ i_* 𝒪_D ⟶ 0`

is short exact.

## Main definitions

* `DCAG.IdealSheafSequence.divisorQuotientMap`: restriction of the structure sheaf to a closed
  subscheme, pushed forward to the ambient scheme: the arrow `𝒪_X ⟶ i_* 𝒪_D`
* `DCAG.IdealSheafSequence.divisorIdealMap`: the inclusion of the ideal sheaf of a closed subscheme
  into the structure sheaf

## Main results

* `DCAG.IdealSheafSequence.divisorIdeal_shortExact`

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.IdealSheafSequence

variable {X : Scheme.{u}} (D : X.IdealSheafData)

/-- Restriction of the structure sheaf to a closed subscheme, pushed forward to the ambient
scheme: the arrow `𝒪_X ⟶ i_* 𝒪_D`. -/
abbrev divisorQuotientMap :
    SheafOfModules.unit (structureSheafRing X.toRingedSpace) ⟶
      (modulePushforward D.subschemeι.toLRSHom.toShHom).obj
        (SheafOfModules.unit (structureSheafRing D.subscheme.toRingedSpace)) :=
  SheafOfModules.unitToPushforwardObjUnit (structureSheafHom D.subschemeι.toLRSHom.toShHom)

/-- The inclusion of the ideal sheaf of a closed subscheme into the structure sheaf. -/
abbrev divisorIdealMap :
    DCAG.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom ⟶
      SheafOfModules.unit (structureSheafRing X.toRingedSpace) :=
  kernel.ι (divisorQuotientMap D)

/-- `𝒪_X ⟶ i_* 𝒪_D` is an epimorphism of `𝒪_X`-modules, for `i` the inclusion of a closed subscheme.
-/
instance epi_divisorQuotientMap : Epi (divisorQuotientMap D) :=
  DCAG.AlgebraicGeometry.ClosedImmersionTFAE.epi_unitToPushforwardObjUnit_of_isClosedImmersion
    D.subschemeι

/-- For a closed subscheme `D` of a scheme `X` with inclusion `i`, the canonical sequence `0 ⟶ ℐ_D ⟶
𝒪_X ⟶ i_* 𝒪_D ⟶ 0` of sheaves of `𝒪_X`-modules is short exact ([Stacks, Tag 0C6K]). -/
@[stacks 0C6K "divisor_ideal_sequence", sga "6 X 5.2.2" "more general"]
theorem divisorIdeal_shortExact :
    ∃ hz : divisorIdealMap D ≫ divisorQuotientMap D = 0,
      (ShortComplex.mk (divisorIdealMap D) (divisorQuotientMap D) hz).ShortExact :=
  ⟨kernel.condition _, ShortComplex.shortExact_mk_kernel_ι _⟩

end DCAG.IdealSheafSequence

end
