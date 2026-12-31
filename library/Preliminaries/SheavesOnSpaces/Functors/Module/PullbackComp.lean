/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/PullbackComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pushforward and pullback of sheaves of modules along compositions

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces.

## Main definitions

* `RingedSpaceModuleAdjunction.modulePushforwardComp`,
  `RingedSpaceModuleAdjunction.modulePushforwardId`: `g_* f_* ≅ (f ≫ g)_*` and `(𝟙 X)_* ≅ 𝟭`.
* `RingedSpaceModuleAdjunction.modulePullbackComp`,
  `RingedSpaceModuleAdjunction.modulePullbackId`: `(f ≫ g)^* ≅ f^* g^*` and `(𝟙 X)^* ≅ 𝟭`.
* `RingedSpaceModuleAdjunction.structureSheafModuleHom`: `f^♯ : 𝒪_Y ⟶ f_* 𝒪_X` as a morphism of
  sheaves of modules.
* `RingedSpaceModuleAdjunction.modulePullbackUnitToUnit`: the corresponding morphism
  `f^* 𝒪_Y ⟶ 𝒪_X`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 0097](https://stacks.math.columbia.edu/tag/0097)
* [Stacks Project, Tag 0095](https://stacks.math.columbia.edu/tag/0095)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Functor

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y Z : RingedSpace.{u, u}}

/-- The morphism `(f ≫ g)^♯` is `g^♯` followed by the pushforward of `f^♯` along `g`. -/
@[ega "0 4.1.1" "partial"]
theorem structureSheafHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    structureSheafHom (f ≫ g) =
      structureSheafHom g ≫ ((opensMap g).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology Z.carrier) (Opens.grothendieckTopology Y.carrier)).map
          (structureSheafHom f) :=
  rfl

/-- The isomorphism `g_* f_* ≅ (f ≫ g)_*` for sheaves of modules. -/
@[stacks 0097 "(1)", ega "0 4.2.6"]
noncomputable def modulePushforwardComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePushforward f ⋙ modulePushforward g ≅ modulePushforward (f ≫ g) :=
  SheafOfModules.pushforwardComp (structureSheafHom g) (structureSheafHom f)

/-- The components of `g_* f_* ≅ (f ≫ g)_*` are identities. -/
@[simp]
theorem modulePushforwardComp_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : SheafOfModules.{u} (structureSheafRing X)) :
    (modulePushforwardComp f g).hom.app F = 𝟙 ((modulePushforward (f ≫ g)).obj F) :=
  rfl

/-- The components of the inverse of `g_* f_* ≅ (f ≫ g)_*` are identities. -/
@[simp]
theorem modulePushforwardComp_inv_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : SheafOfModules.{u} (structureSheafRing X)) :
    (modulePushforwardComp f g).inv.app F = 𝟙 ((modulePushforward (f ≫ g)).obj F) :=
  rfl

/-- The pushforward of a zero morphism is zero. -/
@[simp]
theorem modulePushforward_map_zero (f : X ⟶ Y) (F G : SheafOfModules.{u} (structureSheafRing X)) :
    (modulePushforward f).map (0 : F ⟶ G) = 0 :=
  rfl

/-- The isomorphism `(𝟙 X)_* ≅ 𝟭` for sheaves of modules. -/
noncomputable def modulePushforwardId (X : RingedSpace.{u, u}) :
    modulePushforward (𝟙 X) ≅ 𝟭 (SheafOfModules.{u} (structureSheafRing X)) :=
  SheafOfModules.pushforwardId (structureSheafRing X)

/-- The isomorphism `(𝟙 X)^* ≅ 𝟭` for sheaves of modules. -/
noncomputable def modulePullbackId (X : RingedSpace.{u, u}) :
    modulePullback (𝟙 X) ≅ 𝟭 (SheafOfModules.{u} (structureSheafRing X)) :=
  SheafOfModules.pullbackId (structureSheafRing X)

/-- The isomorphism `(f ≫ g)^* ≅ f^* g^*` for sheaves of modules. -/
@[stacks 0097 "(2)", ega "0 4.3.6"]
noncomputable def modulePullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullback (f ≫ g) ≅ modulePullback g ⋙ modulePullback f :=
  (SheafOfModules.pullbackComp (structureSheafHom g) (structureSheafHom f)).symm

/-- The isomorphism `f^* ≅ g^*` for `f = g`. -/
noncomputable def modulePullbackCongr {f g : X ⟶ Y} (h : f = g) :
    modulePullback f ≅ modulePullback g :=
  eqToIso (congrArg modulePullback h)

/-- The morphism `f^♯ : 𝒪_Y ⟶ f_* 𝒪_X` of sheaves of `𝒪_Y`-modules. It is an abbreviation, so that
the lemmas on `unitToPushforwardObjUnit` apply. -/
noncomputable abbrev structureSheafModuleHom (f : X ⟶ Y) :
    SheafOfModules.unit (structureSheafRing Y) ⟶
      (modulePushforward f).obj (SheafOfModules.unit (structureSheafRing X)) :=
  SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)

/-- As morphisms of sheaves of modules, `(f ≫ g)^♯` is `g^♯` followed by the pushforward of `f^♯`
along `g`. -/
theorem structureSheafModuleHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    structureSheafModuleHom (f ≫ g) =
      structureSheafModuleHom g ≫ (modulePushforward g).map (structureSheafModuleHom f) :=
  rfl

/-- The morphism `f^* 𝒪_Y ⟶ 𝒪_X` that corresponds to `f^♯`. -/
noncomputable def modulePullbackUnitToUnit (f : X ⟶ Y) :
    (modulePullback f).obj (SheafOfModules.unit (structureSheafRing Y)) ⟶
      SheafOfModules.unit (structureSheafRing X) :=
  SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f)

/-- The morphism `f^* 𝒪_Y ⟶ 𝒪_X` corresponds to `f^♯` under `f^* ⊣ f_*`. -/
@[simp]
theorem homEquiv_modulePullbackUnitToUnit (f : X ⟶ Y) :
    (modulePullbackPushforwardAdjunction f).homEquiv _ _ (modulePullbackUnitToUnit f) =
      structureSheafModuleHom f :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

end RingedSpaceModuleAdjunction
