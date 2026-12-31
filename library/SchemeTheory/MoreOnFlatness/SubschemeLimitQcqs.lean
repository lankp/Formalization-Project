/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/SubschemeLimitQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.MoreOnFlatness.SubschemeFiltered
public import SchemeTheory.PropertiesOfSchemes.ExtendIdealSheaf

/-!
# Ideal sheaves on quasi-compact and quasi-separated schemes

On a quasi-compact and quasi-separated scheme, every quasi-coherent ideal sheaf is the supremum of
the quasi-coherent ideal sheaves contained in it whose closed subschemes are of finite presentation.

## Main results

* `DCAG.Flatness.le_iSup_finitePresentationSubscheme`

## References

* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
* [Stacks Project, Tag 0EV9](https://stacks.math.columbia.edu/tag/0EV9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Flatness

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (K : X.IdealSheafData)

/-- On a quasi-compact and quasi-separated scheme, a quasi-coherent ideal sheaf is the supremum of
the ideal sheaves contained in it whose closed subschemes are of finite presentation. -/
theorem le_iSup_finitePresentationSubscheme :
    K ≤ ⨆ J : FinitePresentationSubscheme K, (J : X.IdealSheafData) :=
  (DCAG.IdealSheaf.le_iSup_fg K).trans
    (iSup_le fun J ↦ le_iSup (fun J : FinitePresentationSubscheme K ↦ (J : X.IdealSheafData))
      ⟨J.1, (finitePresentation_subschemeι_iff _).mpr J.2.1, J.2.2⟩)

end DCAG.Flatness

end
