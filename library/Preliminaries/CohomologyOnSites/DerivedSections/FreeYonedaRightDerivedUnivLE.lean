/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/FreeYonedaRightDerivedUnivLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.FreeYonedaSectionsUnivLE
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.DerivedCategories.DerivedCategory.SheafSectionsRightDerived
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheaf cohomology is right-derived sections, in a coefficient universe of its own

For a site `C` with `C : Type u` and `Category.{v} C`, the identification of sheaf cohomology
over an object of the site with the right-derived functor of sections over that object is
available only with the coefficient universe pinned to the homs of the site:
`DCAG.Cohomology.SiteSections.cohomologyIsoRightDerivedSections` is stated for
`[SmallCategory C]` and `Ab.{u}`, and
`DCAG.Cohomology.SpectralLimit.cohomologyIsoRightDerivedSections` for `Opens X` with
`X : TopCat.{u}` and `AddCommGrpCat.{u}`.

That pinning is the one `DerivedSections/FreeYonedaSectionsUnivLE.lean` removes for the
cohomology presheaf itself, and this file carries it through to the comparison with right-derived
sections. The input is the corepresentation: `DCAG.Cohomology.FreeYonedaUnivLE.sectionsAddEquiv`
says that morphisms out of `freeYoneda.obj U` are the sections over `U`, at any coefficient
universe dominating the homs of the site, and
`ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived` turns a corepresentation into the
comparison of `Ext` with right-derived functors. That lemma is already universe-general.

The coefficient universe here is `max u v t` rather than `max v t`: the comparison equates a
functor to `AddCommGrpCat.{max u v t}` — the hom universe of `Sheaf J AddCommGrpCat.{max u v t}`,
in which `preadditiveCoyoneda` takes its values — with sections, which land in the coefficients
themselves, so the coefficients must dominate the objects of the site as well as its homs. On the
site of opens of a space, which is the case of interest, `u = v` and the condition is vacuous.
`freeYoneda` is therefore used at `t := max u t`, which is legitimate because its `t` is free.

## Main definitions

All in the namespace `DCAG.Cohomology.FreeYonedaUnivLE`.

## Main results

* `cohomologyPresheafObjIsoPinned`: at `t := v` the freed cohomology presheaf is Mathlib's
  `CategoryTheory.Sheaf.cohomologyPresheaf`.

## Implementation notes

Only existence is asserted upstream — see
`ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived` — so
`cohomologyPresheafObjIsoRightDerivedSections` is a choice and no compatibility in degree zero
with the canonical map to the right-derived functor is claimed. For the degree-zero statement
that *is* canonical, use `cohomologyPresheafIsoSections`.

These declarations carry no tag. They are infrastructure for [Stacks, Tag 09V3] and the derived
clause of [Stacks, Tag 0DCU], whose statements are the ones that need the freed coefficient
universe.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 0DCU](https://stacks.math.columbia.edu/tag/0DCU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace DCAG.Cohomology.FreeYonedaUnivLE

universe s t v u

noncomputable section

/-- Sections over an object of the site are left exact, at any coefficient universe: the functor
is isomorphic to evaluation of the underlying presheaf, which preserves finite limits. The
library's instances of this fact are stated for `[SmallCategory C]` with `AddCommGrpCat.{u}`
(`DCAG.Cohomology.ModuleComparison.siteSections_preservesFiniteLimits`) and for the site of
opens of a space; the coefficient universe is free here, and is a universe variable of its own
rather than a `max`, so that instance search can solve for it. -/
@[sga "4 V 2.3.1" "left exactness of Γ(X"]
instance preservesFiniteLimits_sheafSections_obj {D : Type u} [Category.{v} D]
    (K : GrothendieckTopology D) (U : D) :
    PreservesFiniteLimits ((sheafSections K AddCommGrpCat.{s}).obj (op U)) :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation K AddCommGrpCat.{s}).symm

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max u v t}]

variable [HasExt.{max u v t} (Sheaf J AddCommGrpCat.{max u v t})]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max u v t})]

section Pinned

/-- **At `t := v` the freed cohomology presheaf is Mathlib's.** `freeYonedaIso` identifies the
free abelian sheaf built on `uliftYoneda.{v}` with the one built on `yoneda`, and `Ext` is
functorial in its first variable, so no statement about
`DCAG.Cohomology.FreeYonedaUnivLE.cohomologyPresheaf` at `t := v` is weaker than the
corresponding statement about `CategoryTheory.Sheaf.cohomologyPresheaf`. -/
def cohomologyPresheafObjIsoPinned {D : Type u} [Category.{v} D]
    (K : GrothendieckTopology D) [HasSheafify K AddCommGrpCat.{v}]
    [HasExt.{v} (Sheaf K AddCommGrpCat.{v})] (F : Sheaf K AddCommGrpCat.{v}) (p : ℕ) (U : D) :
    (cohomologyPresheaf.{v, v} F p).obj (op U) ≅ (Sheaf.cohomologyPresheaf F p).obj (op U) :=
  ((extFunctor p).mapIso ((freeYonedaIso.{v} K).app U).symm.op).app F

end Pinned

end

end DCAG.Cohomology.FreeYonedaUnivLE

end
