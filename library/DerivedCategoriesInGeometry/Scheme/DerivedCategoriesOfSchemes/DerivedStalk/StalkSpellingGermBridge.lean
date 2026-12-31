/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/StalkSpellingGermBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMate

/-!
# The two spellings of the germ map of a pushforward, identified

For a morphism of schemes `f : X ⟶ Y` and a point `x` of `X`, the comparison map on stalks

`(f_*M)_{f x} ⟶ M_x`,  `germ_{f x} s ↦ germ_x s`,

is underlyingly `TopCat.Presheaf.stalkPushforward` of the presheaves of abelian groups, and it is
constructed twice in the library, over two different forms of the stalk ring:

* `DCAG.ClosedImmersion.stalkPushforwardModuleMap`, over the stalk of the sheaf of rings
  `X.ringCatSheaf`;

* `DCAG.ModuleSkyscraper.pushStalkMap`, over the **local ring** `𝒪_{X,x}`, as a morphism of
  functors `f_* ⋙ (−)_{f x} ⟶ (−)_x ⋙ restrictScalars (f^♯_x)`.  It is the mate of the stalk
  formula `(f^*N)_x ≅ N_{f x} ⊗ 𝒪_{X,x}` ([Stacks, Tag 0098]) under `f^* ⊣ f_*`.

This file identifies the two.

## Main definitions

* `AlgebraicGeometry.restrictScalarsStalkPushforwardMap`: the `RingCat`-stalk comparison map read
  in the local-ring spelling, by `AlgebraicGeometry.restrictScalarsStalkObjIso` at both points and
  `AlgebraicGeometry.restrictScalarsStalkMapSquareIso` on the germ square.

## Main results

* `AlgebraicGeometry.pushStalkMap_app_eq_restrictScalarsStalkPushforwardMap`: **the two spellings
  agree.**  At every sheaf of modules `M`, the local-ring comparison map is the `RingCat`-stalk
  comparison map read in the local-ring spelling.

## Implementation notes

A morphism out of a stalk is determined by its values on germs, because every element of a stalk is
a germ (`TopCat.Presheaf.exists_germ_eq`), and the germ formulas of the two maps agree.

`restrictScalarsStalkObjIso` is the identity on underlying abelian groups, and both halves of
`restrictScalarsStalkMapSquareIso` are `ModuleCat.restrictScalarsComp'`, whose components are also
the identity on carriers.  So `restrictScalarsStalkPushforwardMap` and `stalkPushforwardModuleMap`
have the same value on an element, and the germ formula of the latter applies to the former.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 00AE](https://stacks.math.columbia.edu/tag/00AE)
* [Stacks Project, Tag 0E23](https://stacks.math.columbia.edu/tag/0E23)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction

noncomputable section

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

/-! ### The `RingCat`-stalk comparison map, read in the local-ring spelling -/

/-- **The comparison `(f_*M)_{f x} ⟶ M_x` of the `RingCat`-stalk spelling, read over the local
rings.**  `DCAG.ClosedImmersion.stalkPushforwardModuleMap` is a map of modules over the
`RingCat`-valued stalk of the sheaf of rings; restricting scalars along
`AlgebraicGeometry.ringCatStalkRingEquiv` at `f x` and moving the result across
`AlgebraicGeometry.restrictScalarsStalkObjIso` at both points and
`AlgebraicGeometry.restrictScalarsStalkMapSquareIso` on the germ square presents it as a map of
`𝒪_{Y,f x}`-modules of exactly the type of `DCAG.ModuleSkyscraper.pushStalkMap`.

It *is* that map, by `pushStalkMap_app_eq_restrictScalarsStalkPushforwardMap`. -/
def restrictScalarsStalkPushforwardMap (M : X.Modules) :
    (DCAG.ModuleSkyscraper.modulesStalkFunctor Y (f.base x)).obj
        ((Scheme.Modules.pushforward f).obj M) ⟶
      (ModuleCat.restrictScalars.{u, u, u} (f.stalkMap x).hom).obj
        ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).obj M) :=
  (restrictScalarsStalkObjIso (f.base x) ((Scheme.Modules.pushforward f).obj M)).inv ≫
    (ModuleCat.restrictScalars.{u, u, u}
        (ringCatStalkRingEquiv (f.base x)).symm.toRingHom).map
      (DCAG.ClosedImmersion.stalkPushforwardModuleMap f.toLRSHom.toShHom x M) ≫
    (restrictScalarsStalkMapSquareIso f x).hom.app
      (AlgebraicGeometry.SheafOfModules.stalkObj X.ringCatSheaf x M) ≫
    (ModuleCat.restrictScalars.{u, u, u} (f.stalkMap x).hom).map
      (restrictScalarsStalkObjIso x M).hom

/-! ### The identification -/

/-- **The two spellings of the germ map agree.** The mate of the stalk formula
`(f^*N)_x ≅ N_{f x} ⊗ 𝒪_{X,x}` under `f^* ⊣ f_*`, taken over the local ring `𝒪_{X,x}`, is the
`RingCat`-stalk comparison map read over the local rings.

A morphism out of a stalk is determined by its values on germs, every element of a stalk is a
germ by `TopCat.Presheaf.exists_germ_eq`, and on a germ the two maps agree by their two germ
formulas, `DCAG.ModuleSkyscraper.pushStalkMap_germ` and
`DCAG.ClosedImmersion.stalkPushforwardModuleMap_germ`. -/
theorem pushStalkMap_app_eq_restrictScalarsStalkPushforwardMap (M : X.Modules) :
    (DCAG.ModuleSkyscraper.pushStalkMap f x).app M =
      restrictScalarsStalkPushforwardMap f x M := by
  refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
  obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    ((Scheme.Modules.pushforward f).obj M).presheaf s
  rw [DCAG.ModuleSkyscraper.pushStalkMap_germ f x M V hV t]
  exact (DCAG.ClosedImmersion.stalkPushforwardModuleMap_germ
    f.toLRSHom.toShHom x M V hV t).symm

end AlgebraicGeometry

end

end
