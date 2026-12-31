/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/DerivedCountableCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.ModulesOnSites.Colimits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.DerivedCategories.Abelian.GrothendieckAxioms.CountableCoproducts
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.ModulesOnSites.GrothendieckAbelian

/-!
# Countable coproducts in the derived category of presheaves of modules

## Main results

* `DCAG.SheafOfModules.derivedCategoryQ_preservesCountableCoproducts`: the localization from
  complexes of presheaves of modules to the derived category preserves countable coproducts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace DCAG.SheafOfModules

universe r t

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{r})

/-- The localization from complexes of presheaves of modules to the derived category preserves
countable coproducts. -/
theorem derivedCategoryQ_preservesCountableCoproducts
    [HasDerivedCategory.{max u v r t} (PresheafOfModules.{max u v r t} O)]
    (J : Type) [Countable J] :
    PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.Q (C := PresheafOfModules.{max u v r t} O)) :=
  have : IsGrothendieckAbelian.{max u v r t} (PresheafOfModules.{max u v r t} O) :=
    presheafModulesGrothendieck.{u, v, r, t} O
  have := countableAB4_of_isGrothendieckAbelian.{max u v r t}
    (PresheafOfModules.{max u v r t} O)
  DerivedCategory.preservesColimitsOfShape_discrete_Q (PresheafOfModules.{max u v r t} O) J

end DCAG.SheafOfModules

end
