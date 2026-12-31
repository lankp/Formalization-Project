/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/DerivedUpperShriekAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites


/-!
# Sheafification of modules on the small étale site

## Main results

* `AlgebraicGeometry.SmallEtale.hasSheafify_moduleSheaf`: presheaves of `Λ`-modules on the small
  étale site have a sheafification.

## References

* [Stacks Project, Tag 0F5N](https://stacks.math.columbia.edu/tag/0F5N)
* [Stacks Project, Tag 0F6R](https://stacks.math.columbia.edu/tag/0F6R)
* [Stacks Project, Tag 0F59](https://stacks.math.columbia.edu/tag/0F59)
* [Stacks Project, Tag 0F5F](https://stacks.math.columbia.edu/tag/0F5F)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w r

namespace AlgebraicGeometry.SmallEtale

section Module

/-- The functor from `Λ`-modules to their underlying sets preserves filtered colimits. -/
private theorem preservesFilteredColimits_forgetModuleCat (Λ : Type r) [Ring Λ] :
    PreservesFilteredColimits (CategoryTheory.forget (ModuleCat.{w} Λ)) := by
  have : PreservesColimitsOfSize.{w, w} (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{w, r, w, w} Λ
  exact comp_preservesFilteredColimits
    (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) (CategoryTheory.forget AddCommGrpCat.{w})

variable (B : BigEtaleSite.{u}) (S : B.Scheme) (Λ : Type r) [Ring Λ]

/-- Presheaves of `Λ`-modules on the small étale site have a sheafification. -/
instance hasSheafify_moduleSheaf :
    HasSheafify (SmallEtale.topology B S.obj S.property) (ModuleCat.{max (u + 1) v r} Λ) := by
  have := preservesFilteredColimits_forgetModuleCat.{max (u + 1) v r} Λ
  have : EssentiallySmall.{max (u + 1) v r} (SmallEtale B S.obj S.property) := inferInstance
  exact hasSheafifyEssentiallySmallSite.{_, _, _, _, max (u + 1) v r} _ _

end Module

end AlgebraicGeometry.SmallEtale
