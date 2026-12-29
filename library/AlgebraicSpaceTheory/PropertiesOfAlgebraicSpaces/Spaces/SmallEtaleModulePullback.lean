/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfModulesRestrictScalarsCongr
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Pullback of modules along a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`. This file constructs the inverse image `f^* : Mod(𝒪_Y) ⥤ Mod(𝒪_X)` of modules on the
small étale sites and the adjunction `f^* ⊣ f_*` with the direct image
`AlgebraicGeometry.Space.modulePushforward`, at the module universe of the structure rings.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom`: the morphism of small étale ringed
  topoi of `f`, as a `DCAG.Sheaves.RingedToposModules.RingedToposHom`.
* `AlgebraicGeometry.Space.modulePullback`: the inverse image `f^*` of `𝒪_Y`-modules, that is
  `𝒪_X ⊗_{f⁻¹𝒪_Y} f⁻¹(-)`.
* `AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward`: the natural isomorphism
  between the direct image of modules of the morphism of small étale ringed topoi and
  `AlgebraicGeometry.Space.modulePushforward`, whose components are the identity on sections.
* `AlgebraicGeometry.Space.modulePushforwardIso`: the comparison of the two direct images of
  modules, restricting scalars before or after taking the direct image.
* `AlgebraicGeometry.Space.modulePullbackAdjunction`: the adjunction `f^* ⊣ f_*`.

## Main results

* `AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward`: the direct image of modules
  of the morphism of small étale ringed topoi is `AlgebraicGeometry.Space.modulePushforward`.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory
open DCAG.Sheaves.RingedToposModules (pushforwardModules pullbackAdjPushforwardModules)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The morphism of small étale ringed topoi `AlgebraicGeometry.Space.smallEtaleRingedToposHom`
of a morphism of algebraic spaces, as a `DCAG.Sheaves.RingedToposModules.RingedToposHom`. -/
noncomputable def smallEtaleRingedToposModulesHom (f : X ⟶ Y) :
    DCAG.Sheaves.RingedToposModules.RingedToposHom
      (smallEtaleRingedTopos B S hS X) (smallEtaleRingedTopos B S hS Y) :=
  (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom

/-- The pullback `f^*G = 𝒪_X ⊗_{f⁻¹𝒪_Y} f⁻¹G` of `𝒪_Y`-modules along a morphism `f : X ⟶ Y`
of algebraic spaces: the pullback of Stacks 03D6 along the morphism of small étale ringed topoi
of `f`, which Stacks defines by this formula rather than as a left adjoint. That it is left
adjoint to `AlgebraicGeometry.Space.modulePushforward` is
`AlgebraicGeometry.Space.modulePullbackAdjunction`. -/
@[stacks 03LU "pullback"]
noncomputable def modulePullback (f : X ⟶ Y) :
    Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS X.1 X.2 :=
  (smallEtaleRingedToposModulesHom B S hS f).pullbackModules

/-- The direct image of `𝒪_X`-modules attached to the morphism of small étale ringed topoi of
`f` is `AlgebraicGeometry.Space.modulePushforward`. -/
theorem pushforwardModules_eq_modulePushforward (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).pushforwardModules = modulePushforward B S hS f :=
  congrArg (fun φ ↦ moduleDirectImage B S hS f ⋙ SheafOfModules.restrictScalars φ)
    (forgetCommRingSheaf_map_fSharp B S hS f)

/-- The direct image of `𝒪_X`-modules attached to the morphism of small étale ringed topoi of
`f` is isomorphic to `AlgebraicGeometry.Space.modulePushforward`, by the natural isomorphism
whose components are the identity on sections. -/
noncomputable def pushforwardModulesIsoModulePushforward (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).pushforwardModules ≅ modulePushforward B S hS f :=
  Functor.isoWhiskerLeft (moduleDirectImage B S hS f)
    (SheafOfModules.restrictScalarsCongr (forgetCommRingSheaf_map_fSharp B S hS f))

/-- The component-wise identification of the two direct images of modules is the identity on
sections. -/
theorem pushforwardModulesIsoModulePushforward_hom_app_val_app (f : X ⟶ Y)
    (N : Modules.{u, u} B S hS X.1 X.2) (W : (SmallEtale B S hS Y.1)ᵒᵖ)
    (y : ((smallEtaleRingedToposHom B S hS f).pushforwardModules.obj N).val.obj W) :
    ((pushforwardModulesIsoModulePushforward B S hS f).hom.app N).val.app W y = y := rfl

/-- The comparison of the two direct images of modules is the identity on underlying sheaves of
sets. -/
@[simp]
theorem moduleSheafFunctor_map_pushforwardModulesIsoModulePushforward_hom_app (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((pushforwardModulesIsoModulePushforward B S hS f).hom.app F) =
      𝟙 ((smallToposMorphismTypeU B S hS f).pushforward.obj
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) := rfl

/-- The inverse of the comparison of the two direct images of modules is the identity on
underlying sheaves of sets. -/
@[simp]
theorem moduleSheafFunctor_map_pushforwardModulesIsoModulePushforward_inv_app (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((pushforwardModulesIsoModulePushforward B S hS f).inv.app F) =
      𝟙 ((smallToposMorphismTypeU B S hS f).pushforward.obj
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) := rfl

/-- The comparison of the two direct images of modules: the direct image built from the morphism
of small étale ringed topoi, restricting scalars along the inverse-image form `f⁻¹𝒪_Y ⟶ 𝒪_X` of
the structure map and then taking the direct image, is isomorphic to
`AlgebraicGeometry.Space.modulePushforward`, which takes the direct image first and then
restricts along the direct-image form `𝒪_Y ⟶ f_*𝒪_X`. -/
noncomputable def modulePushforwardIso (f : X ⟶ Y) :
    pushforwardModules (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposModulesHom B S hS f) ≅
      modulePushforward B S hS f :=
  (smallEtaleRingedToposHom B S hS f).pushforwardModulesIso ≪≫
    pushforwardModulesIsoModulePushforward B S hS f

/-- Pullback of `𝒪`-modules along a morphism of algebraic spaces is left adjoint to the
pushforward `AlgebraicGeometry.Space.modulePushforward`: there is a bijection
`Hom_{𝒪_X}(f^*G, F) = Hom_{𝒪_Y}(G, f_*F)`, natural in both variables. -/
@[stacks 03LU "the adjunction"]
noncomputable def modulePullbackAdjunction (f : X ⟶ Y) :
    modulePullback B S hS f ⊣ modulePushforward B S hS f :=
  (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposModulesHom B S hS f)).ofNatIsoRight (modulePushforwardIso B S hS f)

end AlgebraicGeometry.Space

end
