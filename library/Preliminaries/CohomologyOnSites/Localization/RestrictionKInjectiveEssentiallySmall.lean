/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/
RestrictionKInjectiveEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.Localization.RestrictionPreservesInjectivesEssentiallySmall

/-!
# Restriction of K-injective complexes to a slice, for essentially small sites

Let `(C, J)` be an essentially small site whose objects may lie in a larger universe than its
morphisms, `R` a sheaf of rings on it and `U` an object of `C`. The extension by zero of sheaves of
modules from `C/U` is exact, and the restriction to `C/U` preserves K-injective complexes.

## Main results

* `DCAG.Sites.ExtensionByZero.OfEssentiallySmall.extensionByZero_exact`: the extension by zero is
  exact.
* `DCAG.Cohomology.Localization.isKInjective_over_of_essentiallySmall`: restriction preserves
  K-injective complexes.

## References

* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero.OfEssentiallySmall

universe u c

variable {C : Type c} [Category.{u} C] [EssentiallySmall.{u} C]
  (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) (U : C)
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The extension by zero of sheaves of modules from `C/U` to an essentially small site `C` is
exact. See [Stacks, Tag 03DJ]. -/
theorem extensionByZero_exact :
    exactFunctor _ _ (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) := by
  have := sheafRestrictionIsRightAdjoint J R U
  let F := SheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
  let adj := SheafOfModules.pullbackPushforwardAdjunction
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
  rw [exactFunctor_iff]
  refine ⟨?_, ?_⟩
  · have : (SheafOfModules.pushforward.{u} (F := Over.forget U)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).Additive :=
      ⟨by intros; ext V x; rfl⟩
    have : F.Additive := adj.left_adjoint_additive
    have : Functor.PreservesMonomorphisms F := extensionByZero_preservesMonomorphisms J R U
    have : PreservesColimits F := adj.leftAdjoint_preservesColimits
    have : Functor.PreservesHomology F :=
      Functor.preservesHomology_of_preservesMonos_and_cokernels F
    exact Functor.preservesFiniteLimits_of_preservesHomology F
  · have : PreservesColimitsOfSize.{0, 0} F := adj.leftAdjoint_preservesColimits
    exact PreservesColimitsOfSize.preservesFiniteColimits F

end DCAG.Sites.ExtensionByZero.OfEssentiallySmall

namespace DCAG.Cohomology.Localization

universe u c

variable {C : Type c} [Category.{u} C] [EssentiallySmall.{u} C]
  (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) (U : C)
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction of sheaves of modules to a slice of an essentially small site is additive. -/
instance additive_overFunctor_of_essentiallySmall :
    (SheafOfModules.overFunctor.{u} R U).Additive :=
  inferInstanceAs (SheafOfModules.pushforward.{u}
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).Additive

/-- The restriction of sheaves of modules on an essentially small site to `C/U` preserves
K-injective complexes. See [Stacks, Tag 08FI]. -/
theorem isKInjective_over_of_essentiallySmall
    (I : CochainComplex (SheafOfModules.{u} R) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((SheafOfModules.overFunctor.{u} R U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) := by
  let F := SheafOfModules.overFunctor.{u} R U
  let G := SheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
  obtain ⟨_, _⟩ := (exactFunctor_iff G).mp
    (DCAG.Sites.ExtensionByZero.OfEssentiallySmall.extensionByZero_exact J R U)
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact F G
    (SheafOfModules.pullbackPushforwardAdjunction (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) I

end DCAG.Cohomology.Localization

end
