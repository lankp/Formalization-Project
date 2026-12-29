/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/ModuleIsoFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.MorphismsOfSchemes.Flat.Module

/-!
# Flatness over the base transfers along an isomorphism of modules

Flatness of an `𝒪_X`-module over the target of a morphism of ringed spaces is a property of
the stalks of the module, so it is invariant under an isomorphism of modules. For morphisms of
schemes it is also unchanged by composing the morphism with an isomorphism.

## Main results

* `AlgebraicGeometry.isFlatOver_of_moduleIso`: flatness over the target transfers along an
  isomorphism of modules.
* `AlgebraicGeometry.isFlatOver_comp_iso` and `AlgebraicGeometry.isFlatOver_comp_iso_iff`:
  flatness over the target is unchanged by composing the morphism with an isomorphism.
* `AlgebraicGeometry.isFlatOver_overPullback_map_iff`: for `X` over `T` and `b : U ⟶ T`, the
  base change of the structure morphism of `X` and the projection `X ×_T U ⟶ U` have the same
  flat modules, the two differing by the isomorphism `T ×_T U ≅ U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- Flatness over the target transfers along an isomorphism of modules on a ringed space. -/
public lemma isFlatOver_of_moduleIso {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {F G : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ G)
    (hF : IsFlatOver f F) : IsFlatOver f G :=
  fun x ↦ isFlatOverAt_of_moduleIso f e x (hF x)

/-! ### Flatness over a target composed with an isomorphism -/

/-- Flatness of a module over the target of a morphism of schemes is preserved by composing
that morphism with an isomorphism. -/
public theorem isFlatOver_comp_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (e : Y ≅ Z)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : IsFlatOver f.toLRSHom.toShHom M) :
    IsFlatOver (f ≫ e.hom).toLRSHom.toShHom M := fun x ↦
  IsFlatOverAt.comp f.toLRSHom.toShHom e.hom.toLRSHom.toShHom M x (hM x)
    (Flat.stalkMap e.hom _)

/-- Flatness of a module over the target of a morphism of schemes is invariant under composing
that morphism with an isomorphism. -/
public theorem isFlatOver_comp_iso_iff {X Y Z : Scheme.{u}} (f : X ⟶ Y) (e : Y ≅ Z)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :
    IsFlatOver f.toLRSHom.toShHom M ↔ IsFlatOver (f ≫ e.hom).toLRSHom.toShHom M := by
  refine ⟨isFlatOver_comp_iso f e M, fun h ↦ ?_⟩
  simpa using isFlatOver_comp_iso (f ≫ e.hom) e.symm M h

/-- For a scheme `X` over `T` and a morphism `b : U ⟶ T`, a module on `X ×_T U` is flat over
`T ×_T U` along the base change of the structure morphism of `X` if and only if it is flat over
`U` along the second projection. -/
public theorem isFlatOver_overPullback_map_iff {T U : Scheme.{u}} (X : Over T) (b : U ⟶ T)
    (N : SheafOfModules.{u} (structureSheafRing (pullback X.hom b).toRingedSpace)) :
    IsFlatOver ((Over.pullback b).map
          (Over.homMk X.hom : X ⟶ Over.mk (𝟙 T))).left.toLRSHom.toShHom N ↔
      IsFlatOver (pullback.snd X.hom b).toLRSHom.toShHom N := by
  have hm : ((Over.pullback b).map (Over.homMk X.hom : X ⟶ Over.mk (𝟙 T))).left ≫
      (asIso (pullback.snd (𝟙 T) b)).hom = pullback.snd X.hom b := by
    dsimp only [Over.pullback, asIso_hom, Comma.mapLeft_obj_hom, Functor.id_obj,
      Over.map_obj_left, Over.map_obj_hom, Over.homMk_left]
    exact pullback.lift_snd _ _ _
  rw [isFlatOver_comp_iso_iff _ (asIso (pullback.snd (𝟙 T) b)) N, hm]

end AlgebraicGeometry
