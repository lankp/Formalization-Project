/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit

/-!
# The stalk of a skyscraper module

Let `X` be a scheme, `x` a point of `X` and `A` a module over the local ring `𝒪_{X, x}`.  The stalk
at `x` of the skyscraper `𝒪_X`-module at `x` with value `A` is `A`.  In particular every
`𝒪_{X, x}`-module is the stalk of an `𝒪_X`-module.

## Main definitions

* `DCAG.ModuleSkyscraper.modulesStalkSkyModulesIso`: the isomorphism of the stalk with `A`.

## Main results

* `DCAG.ModuleSkyscraper.instIsIsoModulesStalkSkyAdjunctionCounit`: the counit of the adjunction
  between the stalk at `x` and the skyscraper at `x` is an isomorphism.

## References

* [Stacks Project, Tag 009B](https://stacks.math.columbia.edu/tag/009B)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace DCAG.ModuleSkyscraper

universe u

/-- The linear map from the stalk at `x` of the skyscraper with value `A` to `A`, which evaluates
a section at `x`, is bijective. -/
theorem bijective_fromStalkLinear_id {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}} {x : X}
    (A : ModuleCat.{u} (R.stalk x)) :
    Function.Bijective (fromStalkLinear (𝟙 (DCAG.Modules.skyscraperPresheaf R x A))).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨U, hU, m, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (DCAG.Modules.skyscraperPresheaf R x A).presheaf s
    have hm : m = 0 := by
      funext p
      exact (fromStalkLinear_germ (𝟙 (DCAG.Modules.skyscraperPresheaf R x A)) U hU m).symm.trans hs
    rw [hm]
    exact map_zero _
  · intro a
    exact ⟨(TopCat.Presheaf.germ (DCAG.Modules.skyscraperPresheaf R x A).presheaf ⊤ x trivial).hom
        (fun _ ↦ a),
      fromStalkLinear_germ (𝟙 (DCAG.Modules.skyscraperPresheaf R x A)) ⊤ trivial (fun _ ↦ a)⟩

/-- The counit of the adjunction between the stalk functor at `x` and the skyscraper functor at
`x` is an isomorphism: the stalk at `x` of a skyscraper at `x` is its value. -/
instance instIsIsoModulesStalkSkyAdjunctionCounit (X : Scheme.{u}) (x : X) :
    IsIso (modulesStalkSkyAdjunction X x).counit := by
  have (A : ModuleCat.{u} (X.presheaf.stalk x)) :
      IsIso ((modulesStalkSkyAdjunction X x).counit.app A) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_fromStalkLinear_id A
  exact NatIso.isIso_of_isIso_app _

/-- The stalk at `x` of the skyscraper `𝒪_X`-module at `x` with value `A` is `A`. -/
noncomputable def modulesStalkSkyModulesIso (X : Scheme.{u}) (x : X)
    (A : ModuleCat.{u} (X.presheaf.stalk x)) :
    (modulesStalkFunctor X x).obj ((skyModulesFunctor X x).obj A) ≅ A :=
  asIso ((modulesStalkSkyAdjunction X x).counit.app A)

end DCAG.ModuleSkyscraper
