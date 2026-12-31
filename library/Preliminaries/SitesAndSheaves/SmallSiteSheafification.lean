/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/SmallSiteSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Sheafification of abelian presheaves on a small site

## Main results

* `CategoryTheory.smallSiteHasSheafify`: abelian presheaves on a small site have a left exact
  sheafification.
* `CategoryTheory.smallSiteWEqualsLocallyBijective`: it inverts exactly the locally bijective
  morphisms.
-/

@[expose] public section

namespace CategoryTheory

universe w

/-- Abelian presheaves on a small site have a left exact sheafification. -/
theorem smallSiteHasSheafify {D : Type w} [SmallCategory D] (K : GrothendieckTopology D) :
    HasSheafify K AddCommGrpCat.{w} := inferInstance

/-- On a small site, the morphisms of abelian presheaves that sheafification inverts are the locally
bijective ones. -/
theorem smallSiteWEqualsLocallyBijective {D : Type w} [SmallCategory D]
    (K : GrothendieckTopology D) : K.WEqualsLocallyBijective AddCommGrpCat.{w} := inferInstance

end CategoryTheory
