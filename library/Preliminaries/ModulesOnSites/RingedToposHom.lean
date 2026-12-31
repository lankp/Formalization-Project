/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pushforward and pullback of sheaves of modules along a morphism of ringed topoi

A morphism of ringed topoi is given here by a continuous functor between the sites, in the opposite
direction, and a morphism from the structure sheaf of the target to the direct image of that of the
source.

## Main definitions

* `AlgebraicGeometry.RingedToposSiteHom`: these morphisms.
* `AlgebraicGeometry.RingedToposSiteHom.pushforwardTopos`: the pushforward of sheaves of modules.
* `AlgebraicGeometry.RingedToposSiteHom.pullbackTopos`: the pullback of sheaves of modules, for
  small sites.
* `AlgebraicGeometry.RingedToposSiteHom.pullbackPushforwardAdjunctionTopos`: the adjunction of
  pullback and pushforward.

## References

* [Stacks, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u v' u' v'' u'' w

namespace AlgebraicGeometry

/-- A morphism of ringed topoi `X ⟶ Y` given by a continuous functor `u : Y.C ⥤ X.C` and a morphism
of sheaves of commutative rings `O_Y ⟶ u_* O_X`. If `u` is only continuous, then the inverse image
of sheaves of sets need not be left exact; it is if `u.IsMorphismOfSites Y.J X.J` holds. -/
structure RingedToposSiteHom (X : RingedTopos.{v, u, w}) (Y : RingedTopos.{v', u', w}) where
  /-- The continuous functor between the underlying sites, in the opposite direction. -/
  u : Y.C ⥤ X.C
  /-- The functor `u` is continuous, so that it induces a pushforward on sheaves. -/
  [isContinuous : u.IsContinuous Y.J X.J]
  /-- The structure map `f^♯ : O_Y ⟶ f_* O_X` of sheaves of commutative rings. -/
  fSharp : Y.O ⟶ (u.sheafPushforwardContinuous CommRingCat.{w} Y.J X.J).obj X.O

attribute [instance] RingedToposSiteHom.isContinuous

namespace RingedToposSiteHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
  {Z : RingedTopos.{v'', u'', w}}

section

variable [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The structure map as a morphism of presheaves of rings. -/
def fSharpPresheaf (f : RingedToposSiteHom X Y) :
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u', v', w} Y.O).obj ⟶
      f.u.op ⋙ (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).obj :=
  Functor.whiskerRight f.fSharp.hom (forget₂ CommRingCat.{w} RingCat.{w})

/-- The structure map as a morphism of sheaves of rings. -/
def fSharpRing (f : RingedToposSiteHom X Y) :
    DCAG.SheafOfModules.Tensor.ringSheaf.{u', v', w} Y.O ⟶
      (f.u.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O) :=
  ObjectProperty.homMk f.fSharpPresheaf

/-- The pushforward of sheaves of modules along a morphism of ringed topoi. -/
@[stacks 03D6 "part (1)", sga "4 Vbis 1.3.6" "special case"]
def pushforwardTopos (f : RingedToposSiteHom X Y) :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u', v', w} Y.O) :=
  SheafOfModules.pushforward.{w}
    (R := DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)
    (S := DCAG.SheafOfModules.Tensor.ringSheaf.{u', v', w} Y.O) f.fSharpRing

/-- The pushforward of sheaves of modules is additive. -/
instance pushforwardTopos_additive (f : RingedToposSiteHom X Y) :
    (f.pushforwardTopos).Additive where
  map_add := by intros; rfl

end

section Pullback

variable {X Y : RingedTopos.{w, w, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The pushforward of presheaves of modules is a right adjoint. -/
instance presheafPushforward_isRightAdjoint (f : RingedToposSiteHom X Y) :
    (PresheafOfModules.pushforward.{w} f.fSharpRing.hom).IsRightAdjoint :=
  Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
    (PresheafOfModules.pullbackObjIsDefined_eq_top f.fSharpPresheaf)

/-- The pullback of sheaves of modules along a morphism of ringed topoi, the left adjoint of the
pushforward. -/
@[stacks 03D6 "part (2), for small sites",
  ega "0 4.3.1" "Ψ* functor", sga "4 IV 13.2.2" "commutative O, sites"]
def pullbackTopos (f : RingedToposSiteHom X Y) :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  SheafOfModules.pullback.{w}
    (R := DCAG.SheafOfModules.Tensor.ringSheaf X.O)
    (S := DCAG.SheafOfModules.Tensor.ringSheaf Y.O) f.fSharpRing

/-- The pullback of sheaves of modules is left adjoint to the pushforward. -/
@[stacks 03D7 "for small sites", sga "4 IV 13.4" "(a) 13.4.1"]
def pullbackPushforwardAdjunctionTopos (f : RingedToposSiteHom X Y) :
    f.pullbackTopos ⊣ f.pushforwardTopos :=
  SheafOfModules.pullbackPushforwardAdjunction.{w}
    (R := DCAG.SheafOfModules.Tensor.ringSheaf X.O)
    (S := DCAG.SheafOfModules.Tensor.ringSheaf Y.O) f.fSharpRing

instance (f : RingedToposSiteHom X Y) : (f.pullbackTopos).IsLeftAdjoint :=
  (f.pullbackPushforwardAdjunctionTopos).isLeftAdjoint

/-- The pullback of sheaves of modules is additive. -/
instance pullbackTopos_additive (f : RingedToposSiteHom X Y) : (f.pullbackTopos).Additive :=
  Adjunction.left_adjoint_additive f.pullbackPushforwardAdjunctionTopos

end Pullback

end RingedToposSiteHom

end AlgebraicGeometry
