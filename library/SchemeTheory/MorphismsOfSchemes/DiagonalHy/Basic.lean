/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalHy/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MorphismsOfSchemes.Locality.Hxy
public import SchemeTheory.MorphismsOfSchemes.DiagonalQuotientPresentation.Basic

/-!
# The section `p₂^♯ b - p₁^♯ b` in the ideal of the diagonal

## Main results

* `DCAG.DiagonalConormalKernel.appLE_coborderRange_delta`: the restriction of `p₂^♯ b - p₁^♯ b` from
  `X ×_S X` to `Δ.coborderRange`.
* `DCAG.DiagonalConormalKernel.delta_mem_ker_diagAppLE`: `Δ^♯` vanishes on `p₂^♯ b - p₁^♯ b`.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.DiagonalConormalKernel

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)

/-- The restriction of `p₂^♯ b - p₁^♯ b` from `X ×_S X` to `Δ.coborderRange` is `deltaAt f U b`. -/
theorem appLE_coborderRange_delta (b : Γ(X, U)) :
    ((pullback.diagonal f).coborderRange.ι.appLE
        (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.chart f U)
        (DCAG.LeibnizDerivation.coborderRange_ι_preimage_ambientChart f U).ge).hom
      (((pullback.snd f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
          (DCAG.LeibnizDerivation.ambientChart_le_snd_preimage f U)).hom b -
        ((pullback.fst f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
          (DCAG.LeibnizDerivation.ambientChart_le_fst_preimage f U)).hom b) =
      DCAG.LeibnizDerivation.deltaAt f U b := by
  rw [map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  rfl

/-- The function `p₂^♯ b - p₁^♯ b` lies in the kernel of `diagAppLE f U`. -/
theorem delta_mem_ker_diagAppLE (b : Γ(X, U)) :
    ((pullback.snd f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_snd_preimage f U)).hom b -
      ((pullback.fst f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_fst_preimage f U)).hom b ∈
      RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom := by
  rw [RingHom.mem_ker, map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    DCAG.DiagonalChart.snd_appLE_comp_diagAppLE,
    DCAG.DiagonalChart.fst_appLE_comp_diagAppLE, sub_self]

end DCAG.DiagonalConormalKernel
