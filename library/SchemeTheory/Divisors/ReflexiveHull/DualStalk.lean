/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveHull/DualStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.MoreOnAlgebra.Reflexive
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import SchemeTheory.Divisors.ReflexiveHull.Adjunction
public import SchemeTheory.Divisors.ReflexiveHull.StructureSheaf

/-!
# Maps of modules on stalks

## Main definitions

* `stalkHom`: the map on stalks of a map of `𝒪_X`-modules, linear over the local ring.

## Main results

* `isIso_of_bijective_stalkHom`: a map of `𝒪_X`-modules that is bijective on stalks is an
  isomorphism.

## References

* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
* [Stacks Project, Tag 0AV3](https://stacks.math.columbia.edu/tag/0AV3)
* [Stacks Project, Tag 0AY4](https://stacks.math.columbia.edu/tag/0AY4)
* [Stacks Project, Tag 0EBH](https://stacks.math.columbia.edu/tag/0EBH)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

open DCAG.SheafOfModules.SheafHomStalk

variable {X : Scheme.{u}}

/-! ### The stalk of the structure sheaf as a module over itself -/

/-- The germ at `x` of a local function, as an element of `ringStalk`. -/
noncomputable abbrev ringGermAt (X : Scheme.{u}) (W : X.Opens) (x : X) (hxW : x ∈ W)
    (a : Γ(X, W)) : ringStalk X.sheaf x :=
  TopCat.Presheaf.germ X.sheaf.obj W x hxW a

/-! ### Stalks of a morphism of modules -/

/-- The map of stalks at `x` induced by a morphism of `𝒪_X`-modules, as an `𝒪_{X,x}`-linear map. -/
noncomputable def stalkHom {F G : X.Modules} (f : F ⟶ G) (x : X) :
    modStalk F x →ₗ[ringStalk X.sheaf x] modStalk G x :=
  stalkLinearMap (f.over ⊤) (Opens.mem_top x)

/-- The defining germ formula for `stalkHom`. -/
theorem stalkHom_germAt {F G : X.Modules} (f : F ⟶ G) (x : X) (W : X.Opens)
    (hxW : x ∈ W) (t : Γ(F, W)) :
    stalkHom f x (germAt F W x hxW t) =
      germAt G W x hxW (Scheme.Modules.Hom.app f W t) :=
  stalkMap_germ (f.over ⊤) (Opens.mem_top x) (le_top (a := W)) hxW t

/-- Taking stalks is functorial. -/
public theorem stalkHom_comp {F G H : X.Modules} (f : F ⟶ G) (g : G ⟶ H) (x : X) :
    stalkHom (f ≫ g) x = (stalkHom g x).comp (stalkHom f x) := by
  refine linearMap_ext fun W hxW t => ?_
  rw [stalkHom_germAt (f ≫ g) x W hxW t, LinearMap.comp_apply,
    stalkHom_germAt f x W hxW t, stalkHom_germAt g x W hxW _]
  rfl

/-- `stalkHom f x` is the map that Mathlib's stalk functor on abelian sheaves produces, with its
`𝒪_{X,x}`-linearity recorded. -/
theorem stalkFunctor_map_apply {F G : X.Modules} (f : F ⟶ G) (x : X)
    (m : modStalk F x) :
    (TopCat.Presheaf.stalkFunctor Ab.{u} x).map
        ((ExtensionByZeroModules.toAb (structureSheaf X.sheaf)).map f) m = stalkHom f x m := by
  obtain ⟨W, hxW, t, rfl⟩ := exists_germ_eq F m
  refine Eq.trans ?_ (stalkHom_germAt f x W hxW t).symm
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply (C := Ab.{u}) W x hxW
    ((ExtensionByZeroModules.toAb (structureSheaf X.sheaf)).map f) t

/-- A morphism of `𝒪_X`-modules which is bijective on every stalk is an isomorphism. -/
theorem isIso_of_bijective_stalkHom {F G : X.Modules} (f : F ⟶ G)
    (h : ∀ x : X, Function.Bijective (stalkHom f x)) : IsIso f := by
  refine ExtensionByZeroModules.isIso_of_stalk_isIso (structureSheaf X.sheaf) f fun x ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b hab ↦ (h x).1 ?_, fun m ↦ ?_⟩
  · exact ((stalkFunctor_map_apply f x a).symm.trans hab).trans
      (stalkFunctor_map_apply f x b)
  · obtain ⟨a, ha⟩ := (h x).2 m
    exact ⟨a, (stalkFunctor_map_apply f x a).trans ha⟩

end DCAG.AlgebraicGeometry.ReflexiveModules

end
