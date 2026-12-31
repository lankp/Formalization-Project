/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfModulesRestrictScalarsCongr
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# The pullback of modules along a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S`.  This file defines the pullback `f^* :
Mod(𝒪_Y) ⥤ Mod(𝒪_X)` on the small étale sites and its adjunction with the direct image
`AlgebraicGeometry.Space.modulePushforward`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom`: the morphism of small étale ringed
  topoi of `f`, as a `DCAG.Sheaves.RingedToposModules.RingedToposHom`.
* `AlgebraicGeometry.Space.modulePullback`: the pullback `𝒪_X ⊗_{f⁻¹𝒪_Y} f⁻¹(-)`.
* `AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward`,
  `AlgebraicGeometry.Space.modulePushforwardIso`: the comparisons of the direct images of modules.
* `AlgebraicGeometry.Space.modulePullbackAdjunction`: the adjunction `f^* ⊣ f_*`.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory
open DCAG.Sheaves.RingedToposModules (pushforwardModules pullbackAdjPushforwardModules)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The morphism `smallEtaleRingedToposHom f` as a `DCAG.Sheaves.RingedToposModules.RingedToposHom`.
-/
noncomputable def smallEtaleRingedToposModulesHom (f : X ⟶ Y) :
    DCAG.Sheaves.RingedToposModules.RingedToposHom
      (smallEtaleRingedTopos B S hS X) (smallEtaleRingedTopos B S hS Y) :=
  (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom

/-- The pullback `f^*G = 𝒪_X ⊗_{f⁻¹𝒪_Y} f⁻¹G` of `𝒪_Y`-modules along a morphism `f : X ⟶ Y` of
algebraic spaces. -/
@[stacks 03LU "pullback"]
noncomputable def modulePullback (f : X ⟶ Y) :
    Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS X.1 X.2 :=
  (smallEtaleRingedToposModulesHom B S hS f).pullbackModules

/-- The direct image of modules of the morphism of ringed topoi of `f` is `modulePushforward f`. -/
theorem pushforwardModules_eq_modulePushforward (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).pushforwardModules = modulePushforward B S hS f :=
  congrArg (fun φ ↦ moduleDirectImage B S hS f ⋙ SheafOfModules.restrictScalars φ)
    (forgetCommRingSheaf_map_fSharp B S hS f)

/-- The direct image of modules of the morphism of ringed topoi of `f` is isomorphic to
`modulePushforward f`. -/
noncomputable def pushforwardModulesIsoModulePushforward (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).pushforwardModules ≅ modulePushforward B S hS f :=
  Functor.isoWhiskerLeft (moduleDirectImage B S hS f)
    (SheafOfModules.restrictScalarsCongr (forgetCommRingSheaf_map_fSharp B S hS f))

/-- The isomorphism `pushforwardModulesIsoModulePushforward` is the identity on sections. -/
theorem pushforwardModulesIsoModulePushforward_hom_app_val_app (f : X ⟶ Y)
    (N : Modules.{u, u} B S hS X.1 X.2) (W : (SmallEtale B S hS Y.1)ᵒᵖ)
    (y : ((smallEtaleRingedToposHom B S hS f).pushforwardModules.obj N).val.obj W) :
    ((pushforwardModulesIsoModulePushforward B S hS f).hom.app N).val.app W y = y := rfl

/-- The isomorphism `pushforwardModulesIsoModulePushforward` is the identity on sheaves of sets. -/
@[simp]
theorem moduleSheafFunctor_map_pushforwardModulesIsoModulePushforward_hom_app (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((pushforwardModulesIsoModulePushforward B S hS f).hom.app F) =
      𝟙 ((smallToposMorphismTypeU B S hS f).pushforward.obj
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) := rfl

/-- The inverse of `pushforwardModulesIsoModulePushforward` is the identity on sheaves of sets. -/
@[simp]
theorem moduleSheafFunctor_map_pushforwardModulesIsoModulePushforward_inv_app (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((pushforwardModulesIsoModulePushforward B S hS f).inv.app F) =
      𝟙 ((smallToposMorphismTypeU B S hS f).pushforward.obj
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) := rfl

/-- The direct image of modules through the morphism `f⁻¹𝒪_Y ⟶ 𝒪_X` is isomorphic to
`modulePushforward f`, which uses the morphism `𝒪_Y ⟶ f_*𝒪_X`. -/
noncomputable def modulePushforwardIso (f : X ⟶ Y) :
    pushforwardModules (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposModulesHom B S hS f) ≅
      modulePushforward B S hS f :=
  (smallEtaleRingedToposHom B S hS f).pushforwardModulesIso ≪≫
    pushforwardModulesIsoModulePushforward B S hS f

/-- The pullback of modules is left adjoint to the direct image. -/
@[stacks 03LU "the adjunction"]
noncomputable def modulePullbackAdjunction (f : X ⟶ Y) :
    modulePullback B S hS f ⊣ modulePushforward B S hS f :=
  (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposModulesHom B S hS f)).ofNatIsoRight (modulePushforwardIso B S hS f)

end AlgebraicGeometry.Space

end
