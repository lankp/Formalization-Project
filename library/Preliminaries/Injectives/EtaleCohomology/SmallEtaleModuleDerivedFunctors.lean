/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleModuleDerivedFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.AlgebraicGeometry.Sites.Etale

/-!
# Sheafification of modules on the small étale site

## Main results

* `DCAG.EtaleCohomology.moduleCat_isGrothendieckAbelian`: the category of modules over a ring that
  is small in the universe of the modules is a Grothendieck abelian category.
* `DCAG.EtaleCohomology.etaleModules_hasSheafify`: presheaves of modules on the small étale site of
  a scheme have a sheafification.

## References

* [Stacks Project, Tag 03S3](https://stacks.math.columbia.edu/tag/03S3)
* [Stacks Project, Tag 079B](https://stacks.math.columbia.edu/tag/079B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe t u r s

namespace DCAG.EtaleCohomology

section Coefficients

variable (Λ : Type r) [Ring Λ]

attribute [local instance] ModuleCat.hasLimitsOfSize

/-- The category of modules over a ring satisfies AB5, in every universe. -/
instance moduleCat_ab5 : AB5 (ModuleCat.{s} Λ) where
  ofShape J _ _ := by
    let : PreservesColimits (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat.{s}) :=
      ModuleCat.forget₂PreservesColimitsOfSize.{s, r, s, s} Λ
    exact HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat.{s})

/-- The category of modules over a ring that is small in the universe of the modules is a
Grothendieck abelian category. -/
instance moduleCat_isGrothendieckAbelian [Small.{s} Λ] :
    IsGrothendieckAbelian.{s} (ModuleCat.{s} Λ) where

/-- Presheaves of modules on a small site have a sheafification. -/
instance moduleCat_hasSheafify {C : Type s} [SmallCategory C] (J : GrothendieckTopology C)
    [Small.{s} Λ] : HasSheafify J (ModuleCat.{s} Λ) := by
  let : PreservesColimits (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat.{s}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{s, r, s, s} Λ
  let : PreservesFilteredColimits (forget (ModuleCat.{s} Λ)) :=
    comp_preservesFilteredColimits
      (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat) (forget AddCommGrpCat)
  exact HasSheafify.mk' _ _ (plusPlusAdjunction J (ModuleCat.{s} Λ))

end Coefficients

section Category

variable (Λ : Type r) [Ring Λ] (X : Scheme.{u})

attribute [local instance] ModuleCat.hasLimitsOfSize

/-- Presheaves of modules on the small étale site of a scheme have a sheafification. -/
instance etaleModules_hasSheafify :
    HasSheafify X.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ) :=
  hasSheafifyEssentiallySmallSite.{_, _, _, _, max (u + 1) r} _ _

end Category

end DCAG.EtaleCohomology
