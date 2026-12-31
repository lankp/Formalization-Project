/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/AbelianSheafificationExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Sheafification of abelian presheaves on an essentially small site

## Main results

* `CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall`: abelian
  presheaves on an essentially small site have a left exact sheafification.

## References

* [Stacks Project, Tag 00WI](https://stacks.math.columbia.edu/tag/00WI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.GrothendieckTopology

/-- Presheaves of abelian groups in `Type w` on a site that is essentially `w`-small have a left
exact sheafification. -/
theorem hasSheafify_addCommGrpCat_of_essentiallySmall.{w, v, u} {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [EssentiallySmall.{w} C] :
    HasSheafify J AddCommGrpCat.{w} :=
  have : HasSheafify ((equivSmallModel.{w} C).inverse.inducedTopology J) AddCommGrpCat.{w} :=
    inferInstance
  hasSheafifyEssentiallySmallSite.{v, w, u, w + 1, w} J _

end CategoryTheory.GrothendieckTopology
