/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafifyStalk/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ExtensionByInitial
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stalks of inverse images

For a continuous map `f : X ⟶ Y` and a sheaf `F` on `Y`, the stalk of the sheaf `f⁻¹F` at `x` is the
stalk of `F` at `f(x)`.

## Main definitions

* `DCAG.SheafifyStalk.stalkSheafPullbackIso`: the isomorphism `(f⁻¹F)_x ≅ F_{f(x)}`.
* `DCAG.SheafifyStalk.stalkInverseImageIso`: the isomorphism for a sheaf of commutative rings and a
  morphism of schemes.
* `DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso`: the isomorphism `(g⁻¹𝒪_S)_t ≅
  𝒪_{S,g(t)}`.

## Main results

* `DCAG.SheafifyStalk.stalkPushforward_naturality`: the morphism of stalks for direct images of
  presheaves is natural.
* `DCAG.SheafifyStalk.isRightAdjoint_presheafOfModules_pushforward`: the direct image of presheaves
  of modules is a right adjoint. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe v u

noncomputable section

namespace DCAG.SheafifyStalk

section Naturality

open TopCat.Presheaf

attribute [local implicit_reducible] TopCat.Presheaf.stalk

variable (C : Type u) [Category.{v} C] [HasColimits.{v} C] {X Y : TopCat.{v}}

/-- The morphism of stalks `(f_* P)_{f(x)} ⟶ P_x` is natural in the presheaf `P`. -/
@[ega "0 3.4.4"]
public theorem stalkPushforward_naturality (f : X ⟶ Y) {P Q : X.Presheaf C} (β : P ⟶ Q)
    (x : X) :
    (stalkFunctor C (f x)).map ((TopCat.Presheaf.pushforward C f).map β) ≫
        stalkPushforward C f Q x =
      stalkPushforward C f P x ≫ (stalkFunctor C x).map β := by
  refine stalk_hom_ext _ fun U hU => ?_
  simpa using (stalkFunctor_map_germ ((Opens.map f).obj U) x hU β).symm

end Naturality

section SheafPullback

variable {X Y : TopCat.{v}} (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
variable [∀ P Q, FunLike (FA P Q) (CA P) (CA Q)] [ConcreteCategory.{v} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- For a sheaf `F` on `Y` and a continuous map `f : X ⟶ Y`, the stalk of `f⁻¹F` at `x` is the stalk
of `F` at `f(x)`. -/
@[ega "0 3.7.2" "more general"]
public def stalkSheafPullbackIso (f : X ⟶ Y) (F : TopCat.Sheaf A Y) (x : X) :
    ((TopCat.Sheaf.pullback A f).obj F).presheaf.stalk x ≅ F.presheaf.stalk (f x) :=
  (TopCat.Presheaf.stalkFunctor A x).mapIso
      ((TopCat.Sheaf.forget A X).mapIso ((TopCat.Sheaf.pullbackIso A f).app F)) ≪≫
    (TopCat.Presheaf.ExtensionByInitial.stalkSheafifyIso
      ((TopCat.Presheaf.pullback A f).obj F.presheaf) x).symm ≪≫
    (TopCat.Presheaf.stalkPullbackIso A f F.presheaf x).symm

section

attribute [local implicit_reducible] TopCat.Presheaf.stalk

/-- The inverse of `stalkSheafPullbackIso` is the morphism to the stalk of the inverse image of
presheaves followed by the isomorphisms with the stalks of its sheafification and of `f⁻¹F`. -/
public theorem stalkSheafPullbackIso_inv (f : X ⟶ Y) (F : TopCat.Sheaf A Y) (x : X) :
    (stalkSheafPullbackIso A f F x).inv =
      (TopCat.Presheaf.stalkPullbackHom A f F.presheaf x ≫
          (TopCat.Presheaf.ExtensionByInitial.stalkSheafifyIso
            ((TopCat.Presheaf.pullback A f).obj F.presheaf) x).hom) ≫
        (TopCat.Presheaf.stalkFunctor A x).map ((TopCat.Sheaf.pullbackIso A f).inv.app F).hom :=
  rfl

end

end SheafPullback

section Schemes

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- The stalk at `t` of the inverse image of a sheaf of commutative rings `A` under a morphism of
schemes `g` is the stalk of `A` at `g(t)`. -/
public def stalkInverseImageIso (A : TopCat.Sheaf CommRingCat.{u} S.toTopCat) (t : T) :
    ((TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj A).presheaf.stalk t ≅
      A.presheaf.stalk (g.base t) :=
  stalkSheafPullbackIso CommRingCat.{u} g.base A t

/-- The stalk of `g⁻¹𝒪_S` at `t` is `𝒪_{S,g(t)}`. -/
public def stalkInverseImageStructureSheafIso (t : T) :
    ((TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj S.sheaf).presheaf.stalk t ≅
      S.presheaf.stalk (g.base t) :=
  stalkInverseImageIso g S.sheaf t

end Schemes

section Modules

/-- The direct image of presheaves of modules along the morphism of presheaves underlying a morphism
of sheaves of rings is a right adjoint. -/
public theorem isRightAdjoint_presheafOfModules_pushforward {X Y : TopCat.{u}} {f : X ⟶ Y}
    {R : TopCat.Sheaf RingCat.{u} X} {S : TopCat.Sheaf RingCat.{u} Y}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology ↑Y) (Opens.grothendieckTopology ↑X)).obj R) :
    (PresheafOfModules.pushforward.{u} φ.hom).IsRightAdjoint :=
  inferInstanceAs (PresheafOfModules.pushforward.{u}
    (show S.obj ⟶ (Opens.map f).op ⋙ R.obj from φ.hom)).IsRightAdjoint

end Modules

end DCAG.SheafifyStalk

end

end
