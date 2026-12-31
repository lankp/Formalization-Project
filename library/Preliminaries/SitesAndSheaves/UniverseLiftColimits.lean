/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/UniverseLiftColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Preliminaries.SitesAndSheaves.SheafComposeColimits

/-!
# The universe lift of abelian sheaves preserves colimits

## Main results

* `DCAG.Sheaves.UniverseLift.sheafCompose_uliftFunctor_preservesColimits`: composition of abelian
  sheaves with the universe lift of abelian groups preserves colimits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t

namespace DCAG.Sheaves.UniverseLift

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{max t w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max t w}]

/-- The universe lift of abelian sheaves preserves colimits. -/
theorem sheafCompose_uliftFunctor_preservesColimits :
    PreservesColimitsOfSize.{w, w} (sheafCompose J AddCommGrpCat.uliftFunctor.{t, w}) where
  preservesColimitsOfShape := preservesColimitsOfShape_sheafCompose J _ _

end DCAG.Sheaves.UniverseLift
