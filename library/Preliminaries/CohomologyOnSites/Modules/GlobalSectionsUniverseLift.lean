/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/GlobalSectionsUniverseLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Modules.SectionUniverseLift
public import Preliminaries.ModulesOnSites.Sheaf.UliftForPresentationPreservesInjectives
public import Preliminaries.SitesAndSheaves.UniverseLiftDerived

/-!
# The cohomology of a sheaf of modules does not depend on the universe of its sections

Let `R` be a sheaf of rings on a site `C` and `M` a sheaf of `R`-modules. The cohomology
`Hⁱ(C, M)` of Stacks 071H is the right derived functor of the global sections functor
`DCAG.Cohomology.SiteModules.globalSectionsFunctor`, computed among sheaves of modules whose
sections lie in a fixed universe. Raising that universe by `SheafOfModules.uliftForPresentation`
does not change it: the cohomology of the lifted module is the universe lift of the cohomology of
`M`, linearly over the ring `Γ(C, R)` of global sections of the structure sheaf.

## Main definitions

The constructions of this file are those of
`library/Preliminaries/CohomologyOnSites/Modules/SectionUniverseLift.lean`; the names below
are kept as aliases of them.

* `DCAG.Cohomology.SiteModules.globalSectionsUliftForPresentationIso`: global sections commute
  with the universe lift of the sections, naturally in the sheaf of modules; an alias of
  `DCAG.Cohomology.SiteModules.globalSectionsUliftIso`.
* `DCAG.Cohomology.SiteModules.rightDerivedGlobalSectionsUliftForPresentationIso`: **the
  cohomology of the universe lift of a sheaf of modules is the universe lift of its cohomology**,
  naturally, in every degree; an alias of
  `DCAG.Cohomology.SiteModules.rightDerivedGlobalSectionsUliftIso`.

## Implementation notes

Global sections commute with the lift on the nose, sectionwise. The lift is exact and preserves
injective objects (`SheafOfModules.uliftForPresentationFunctor_preservesInjectiveObjects`), and
the universe lift of modules is exact, so `CategoryTheory.Functor.rightDerivedIsoOfSquare`
applies. The comparison runs from the universe `max v r` of the morphisms of the site and of the
rings to a universe `max u v r t` containing the site.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe t u v r m

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{r})

attribute [local instance 5000] SheafOfModules.instAbelian

variable [HasSheafify J AddCommGrpCat.{max v r}] [J.WEqualsLocallyBijective AddCommGrpCat.{max v r}]
  [HasSeparator (SheafOfModules.{max v r} R)] [HasInjectiveResolutions (SheafOfModules.{max v r} R)]
  [HasSheafify J AddCommGrpCat.{max u v r t}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v r t}]
  [HasInjectiveResolutions (SheafOfModules.{max u v r t} R)]

/-- **The cohomology of the universe lift of a sheaf of modules is the universe lift of its
cohomology.** For a sheaf of `R`-modules `M` with sections in the universe `max v r` and every
degree `q`, `H^q(C, M)` lifted to the universe `max u v r t` is `H^q` of the universe lift of `M`,
naturally in `M`, as modules over the global sections of `R`. -/
alias rightDerivedGlobalSectionsUliftForPresentationIso :=
  DCAG.Cohomology.SiteModules.rightDerivedGlobalSectionsUliftIso

end DCAG.Cohomology.SiteModules

end
