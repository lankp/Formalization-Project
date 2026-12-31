/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/ModuleFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Geometry.RingedSpace.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pushforward and pullback of sheaves of modules on ringed spaces

## Main definitions

* `Modules`: the category of sheaves of modules on a ringed space.
* `pushforward`, `pullback`: the functors `f_*` and `f^*` of a morphism `f`.
* `pullbackPushforwardAdjunction`: the adjunction `f^* ⊣ f_*`.
* `pushforwardComp`, `pullbackComp`: the isomorphisms `(f ≫ g)_* ≅ g_* f_*` and
  `(f ≫ g)^* ≅ f^* g^*`.

## References

* [Stacks Project, Tag 0097](https://stacks.math.columbia.edu/tag/0097)
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

/-- The structure sheaf of a ringed space, as a sheaf of rings. It is an abbreviation, so that the
instances on the composition with the forgetful functor apply. -/
@[ega "0 4.1.1"]
abbrev ringCatSheaf (X : RingedSpace.{u}) :
    TopCat.Sheaf RingCat.{u} (X : TopCat) :=
  (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj X.sheaf

/-- The morphism of sheaves of rings `𝒪_Y ⟶ f_* 𝒪_X` of a morphism `f : X ⟶ Y`. -/
noncomputable def toRingCatSheafHom {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    ringCatSheaf Y ⟶
      ((Opens.map f.hom.base).sheafPushforwardContinuous _ _ _).obj
        (ringCatSheaf X) where
  hom := Functor.whiskerRight f.hom.c _

/-- The category of sheaves of modules on a ringed space. It is an abbreviation, so that the
instances on `SheafOfModules` apply. -/
@[ega "0 4.1.3" "special case",
  sga "2 I 1.7" "partial",
  sga "4 II 6.3.2" "special case",
  sga "4 II 6.7" "special case",
  sga "4 IV 11.1.2" "special case",
  sga "4 V 3.5" "special case",
  sga "4 V 6.13" "special case",
  sga "6 I 4.8" "partial",
  sga "6 II 2.0" "Mod for a ringed space",
  sga "6 II 2.3.2" "Mod(S), special case",
  sga "6 III 5.1" "special case"]
abbrev Modules (X : RingedSpace.{u}) : Type _ :=
  SheafOfModules.{u} (ringCatSheaf X)

/-- The pushforward `f_*` of sheaves of modules. -/
@[ega "0 12.2.1",
  ega "0 4.2.1",
  ega "II 1.1.1" "partial",
  sga "3 VIIA 1.1" "more general",
  sga "4 IV 11.2.2" "special case",
  sga "4 IV 13.2.1" "special case",
  sga "4 Vbis 1.3.6" "special case"]
noncomputable def pushforward {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    Modules X ⥤ Modules Y :=
  SheafOfModules.pushforward.{u} (toRingCatSheafHom f)

/-- The functor `f_*` of sheaves of modules has a left adjoint. -/
instance isRightAdjoint_pushforward_toRingCatSheafHom {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    (SheafOfModules.pushforward.{u} (toRingCatSheafHom f)).IsRightAdjoint :=
  haveI : (PresheafOfModules.pushforward.{u} (toRingCatSheafHom f).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  SheafOfModules.instIsRightAdjointPushforward (toRingCatSheafHom f)

/-- The pullback `f^*` of sheaves of modules. -/
@[ega "0 4.3.1",
  ega "I 9.1.8" "more general",
  ega "III 1.4.15" "partial",
  ega "III 4.7.1" "more general",
  ega "IV 2.1.4" "more general",
  ega "IV 2.5.1",
  ega "IV 9.4.1" "more general",
  sga "3 I 4.6.1" "more general",
  sga "3 III 0.1.4" "more general",
  sga "4 IV 13.2.2" "special case",
  sga "4 Vbis 1.3.6" "special case",
  sga "4 XVII 4.1" "special case",
  sga "6 IV 2.6" "special case",
  sga "6 VI 2.3.1" "more general"]
noncomputable def pullback {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    Modules Y ⥤ Modules X :=
  SheafOfModules.pullback.{u} (toRingCatSheafHom f)

/-- The adjunction `f^* ⊣ f_*` for sheaves of modules. -/
@[ega "0 4.4.3",
  ega "III 7.7.9" "more general",
  sga "3 I 4.6.4" "more general",
  sga "3 VIB 11.4" "Last equality of (†)",
  sga "4 IV 13.4" "special case",
  sga "4 IV 14.2" "partial",
  sga "4 Vbis 1.3.6" "adjunction φ* ⊣ φ_*",
  sga "6 VI 2.3.1" "more general"]
noncomputable def pullbackPushforwardAdjunction {X Y : RingedSpace.{u}}
    (f : X ⟶ Y) : pullback f ⊣ pushforward f :=
  SheafOfModules.pullbackPushforwardAdjunction _

/-- The morphism `𝒪_Z ⟶ (f ≫ g)_* 𝒪_X` is the composition of `𝒪_Z ⟶ g_* 𝒪_Y` and the pushforward of
`𝒪_Y ⟶ f_* 𝒪_X`. -/
@[ega "0 4.1.1" "partial"]
lemma toRingCatSheafHom_comp {X Y Z : RingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toRingCatSheafHom (f ≫ g) =
      toRingCatSheafHom g ≫
        ((Opens.map g.hom.base).sheafPushforwardContinuous
          RingCat.{u} _ _).map (toRingCatSheafHom f) := by
  apply (fullyFaithfulSheafToPresheaf _ _).map_injective
  ext U : 2
  rfl

/-- The isomorphism `(f ≫ g)_* ≅ g_* f_*` for sheaves of modules. -/
@[stacks 0097 "(1)", ega "0 4.2.6"]
noncomputable def pushforwardComp {X Y Z : RingedSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforward (f ≫ g) ≅ pushforward f ⋙ pushforward g :=
  SheafOfModules.pushforwardCongr (toRingCatSheafHom_comp f g) ≪≫
    (SheafOfModules.pushforwardComp.{u}
      (toRingCatSheafHom g) (toRingCatSheafHom f)).symm

/-- The isomorphism `(f ≫ g)^* ≅ f^* g^*` for sheaves of modules. -/
@[stacks 0097 "(2)", ega "0 4.3.6"]
noncomputable def pullbackComp {X Y Z : RingedSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (f ≫ g) ≅ pullback g ⋙ pullback f :=
  Adjunction.leftAdjointUniq
    (pullbackPushforwardAdjunction (f ≫ g))
    (((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)).ofNatIsoRight (pushforwardComp f g).symm)
