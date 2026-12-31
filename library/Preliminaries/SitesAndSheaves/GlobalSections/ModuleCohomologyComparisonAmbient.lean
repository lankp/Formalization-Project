/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonAmbient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonUniverses

/-!
# Derived global sections of modules and of abelian sheaves

On a site with a sheaf of rings `O`, with sections in a universe containing that of the site, the
derived global sections of a sheaf of `O`-modules agree with those of the underlying abelian
sheaf.

## Main definitions

* `ModuleSheafCohomology.globalSectionsComparisonIsoAmbient`: the isomorphism.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SiteModules

namespace ModuleSheafCohomology

attribute [local instance] Univ.gamma_additive

universe u v r w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (O : Sheaf J RingCat.{r})

/-- In every degree the derived global sections of a sheaf of `O`-modules are those of the
underlying abelian sheaf. -/
def globalSectionsComparisonIsoAmbient (n : ℕ) :
    have : EnoughInjectives (Sheaf J Ab.{max u v r w}) :=
      site_enoughInjectives_addCommGrp.{u, v, max r w} (J := J)
    have : HasInjectiveResolutions (Sheaf J Ab.{max u v r w}) := inferInstance
    (SheafOfModules.toSheaf.{max u v r w} O ⋙ Sheaf.Γ J Ab.{max u v r w}).rightDerived n ≅
      SheafOfModules.toSheaf.{max u v r w} O ⋙ (Sheaf.Γ J Ab.{max u v r w}).rightDerived n :=
  have : EnoughInjectives (Sheaf J Ab.{max u v r w}) :=
    site_enoughInjectives_addCommGrp.{u, v, max r w} (J := J)
  have : HasInjectiveResolutions (Sheaf J Ab.{max u v r w}) := inferInstance
  have := site_hasExt_addCommGrp.{u, v, max r w} (J := J)
  Univ.globalSectionsComparisonIso.{max v w, r, u, v} J O n

end ModuleSheafCohomology
