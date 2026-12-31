/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GlobalPresentationOfPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Preliminaries.SitesAndSheaves.UniverseLiftColimits
public import SchemeTheory.Descent.SectionUniverseLiftColimits

/-!
# The lift of sheaves of modules to a larger universe preserves colimits

## Main results

* `SheafOfModules.uliftForPresentationFunctor_preservesColimits`: this statement.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The lift of sheaves of modules to a larger universe preserves colimits. -/
theorem uliftForPresentationFunctor_preservesColimits
    [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    [HasWeakSheafify J AddCommGrpCat.{max t m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max t m}] :
    PreservesColimitsOfSize.{m, m} (uliftForPresentationFunctor.{u, v, r, m, t} (R := R)) := by
  let F := uliftForPresentationFunctor.{u, v, r, m, t} (R := R)
  let G := SheafOfModules.toSheaf.{max t m} R
  have h1 : PreservesColimitsOfSize.{m, m} (SheafOfModules.toSheaf.{m} R) :=
    preservesColimitsOfSize_shrink _
  have h2 : PreservesColimitsOfSize.{m, m} G :=
    preservesColimitsOfSize_of_univLE.{max m u t, max m t, m, m, _, _, _, _} _
  have h3 : PreservesColimitsOfSize.{m, m}
      (sheafCompose J AddCommGrpCat.uliftFunctor.{t, m}) :=
    DCAG.Sheaves.UniverseLift.sheafCompose_uliftFunctor_preservesColimits
  have e : F ⋙ G ≅
      SheafOfModules.toSheaf.{m} R ⋙ sheafCompose J AddCommGrpCat.uliftFunctor.{t, m} :=
    Iso.refl _
  have := h1
  have := h2
  have := h3
  let : PreservesColimitsOfSize.{m, m} (F ⋙ G) := preservesColimits_of_natIso e.symm
  let : ReflectsColimitsOfSize.{m, m} G := reflectsColimits_of_reflectsIsomorphisms
  exact preservesColimits_of_reflects_of_preserves F G

end SheafOfModules

end
