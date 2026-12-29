/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/NativeCohomologyAndColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef

/-!
# Native cohomology of abelian sheaves and filtered colimits over a quasi-compact open

Stacks 01FF says that cohomology over a quasi-compact open commutes with filtered colimits. This
file runs its induction directly for abelian sheaves on the site of opens and Mathlib's native
cohomology `Sheaf.H'`, rather than for sheaves of modules and the cohomology functor
`(secF R U).rightDerived q` of
`DCAG.Cohomology.Vanishing.isIso_colimit_post_Hfunctor_of_isCompact`. The induction has three
inputs:

* the `δ`-functor structure: the corepresentation of sections,
  `ModuleSheafCohomology.evaluationRepresentation`, is stated for `Sheaf J AddCommGrpCat`, so
  `ModuleSheafCohomology.selfDerivedDeltaFunctor` transports the `δ`-functor structure of `Ext`
  onto `fun n => ((sheafSections _ _).obj (op U)).rightDerived n` directly;
* the degree-zero input, Stacks 009F for abelian sheaves,
  `DCAG.Cohomology.Sections.preservesColimitsOfShape_sheafSections_of_isCompact`;
* the vanishing input `Hⁿ⁺¹(U, colimᵢ Iᵢ) = 0` for a filtered system of injective abelian
  sheaves, which is taken as a hypothesis here.

## Main definitions

* `abSections` is sections over `U` of an abelian sheaf, as a functor on abelian sheaves.
* `H'functor` is `Sheaf.H' · q U` read as a functor in the sheaf variable; it is *definitionally*
  `Abelian.extFunctorObj (freeOfOpen U) q`.
* `cohomologyDeltaFunctor` is the `δ`-functor on abelian sheaves whose degree-`n` component is
  literally `(abSections U).rightDerived n`.

## Main results

* `nonempty_H'functor_iso_rightDerived`: the functor-level form of
  `DCAG.Cohomology.SpectralLimit.cohomologyIsoRightDerivedSections`, which is what lets the
  statement be moved between the `Sheaf.H'` and the right-derived spellings.

## Implementation notes

The universes are all equal, as in the module spelling.

`preservesColimitsOfShape_sheafSections_of_isCompact` is a `theorem` and not an instance, since
`hBasis`, `hInter` and `hU` cannot be inferred; `isIso_colimit_post_rightDerived_of_isZero`
accordingly takes `PreservesColimitsOfShape I (abSections U)` as an instance binder and
`isIso_colimit_post_H'functor_of_isCompact` discharges it with a `have`.

`abSections U` is spelled through `sheafSections (Opens.grothendieckTopology X) AddCommGrpCat`
rather than as `DCAG.Cohomology.SpectralLimit.sections X U`, and the ambient space as a
`Type u` with a topology rather than as a `TopCat`.  Both are forced by instance resolution:
`TopCat.Sheaf` is a semireducible `def` over `Sheaf (Opens.grothendieckTopology X)`, so the
`IsGrothendieckAbelian`, `HasExt` and `HasExactColimitsOfShape` instances that
`CategoryTheory.DeltaFunctor.isIso_colimit_post_of_isIso_zero` and
`ModuleSheafCohomology.selfDerivedDeltaFunctor` require are not found at the `X.Sheaf` spelling,
and the degree-zero input is stated for a plain topological space.  A consumer holding
`X : TopCat` applies these to `(X : Type u)`.

## References

* [Stacks Project, Tag 01FF](https://stacks.math.columbia.edu/tag/01FF)
* [Stacks Project, Tag 009F](https://stacks.math.columbia.edu/tag/009F)
* [Stacks Project, Tag 0A37](https://stacks.math.columbia.edu/tag/0A37)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Abelian
open ModuleSheafCohomology
open DCAG.Cohomology.Sections

universe u

namespace DCAG.Cohomology.AbelianColimit

variable {X : Type u} [TopologicalSpace X]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-! ### Sections, the free abelian sheaf on an open, and native cohomology as a functor -/

/-- Sections over `U` of an abelian sheaf on the site of opens of `X`, as a functor on abelian
sheaves.  This is `DCAG.Cohomology.SpectralLimit.sections X U` at the spelling of the site
rather than of a `TopCat`. -/
abbrev abSections (U : Opens X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)

/-- Mathlib's native cohomology `Sheaf.H' · q U` read as a functor in the sheaf variable: the
cohomology presheaf functor followed by evaluation at `U`.  By construction of
`Sheaf.cohomologyPresheafFunctor` this is definitionally the `Ext`-functor out of
`freeOfOpen U`, which is what `H'functor_eq_extFunctorObj` records. -/
abbrev H'functor (U : Opens X) (q : ℕ) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) q ⋙
    (evaluation ((Opens X)ᵒᵖ) AddCommGrpCat.{u}).obj (op U)

/-- Sections over an open subset are left exact: the functor is evaluation of the underlying
presheaf, so this is left exactness of the inclusion of sheaves into presheaves followed by left
exactness of evaluation in a functor category. -/
instance preservesFiniteLimits_abSections (U : Opens X) :
    PreservesFiniteLimits (abSections U) :=
  inferInstanceAs <| PreservesFiniteLimits
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation ((Opens X)ᵒᵖ) AddCommGrpCat.{u}).obj (op U))

/-- **Native sheaf cohomology is right-derived sections, as functors.**  Sections over `U` of an
abelian sheaf are corepresented by `freeOfOpen U`, so the general comparison
`ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived` applies.  This is the
functor-level form of `DCAG.Cohomology.SpectralLimit.cohomologyIsoRightDerivedSections`; as
there, only existence of the comparison is asserted. -/
theorem nonempty_H'functor_iso_rightDerived (U : Opens X) (q : ℕ) :
    Nonempty (H'functor U q ≅ (abSections U).rightDerived q) :=
  nonempty_extFunctorObj_iso_rightDerived (abSections U) _
    (evaluationRepresentation (Opens.grothendieckTopology X) U) q

end DCAG.Cohomology.AbelianColimit

end
