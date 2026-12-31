/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposPullbackEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall

/-!
# Pullback of sheaves of modules along a morphism of ringed topoi, for essentially small sites

The site of the target is essentially small and the site of the source is locally small, for the
universe of the modules.

## Main definitions

* `AlgebraicGeometry.RingedToposSiteHom.pullbackToposGeneral`: the pullback of sheaves of modules.
* `AlgebraicGeometry.RingedToposSiteHom.pullbackPushforwardAdjunctionToposGeneral`: the adjunction
  of pullback and pushforward.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u v' u' w

namespace AlgebraicGeometry.RingedToposSiteHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [EssentiallySmall.{w} Y.C] [LocallySmall.{w} X.C]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The pullback of sheaves of modules along a morphism of ringed topoi, the left adjoint of the
pushforward. -/
@[stacks 03D6 "part (2), for an essentially small site of the target"]
def pullbackToposGeneral (f : RingedToposSiteHom X Y) :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  SheafOfModules.pullback.{w} f.fSharpRing

/-- The pullback of sheaves of modules is left adjoint to the pushforward. -/
@[stacks 03D7 "for an essentially small site of the target"]
def pullbackPushforwardAdjunctionToposGeneral (f : RingedToposSiteHom X Y) :
    f.pullbackToposGeneral ⊣ f.pushforwardTopos :=
  SheafOfModules.pullbackPushforwardAdjunction.{w} f.fSharpRing

/-- The pushforward of presheaves of modules is a right adjoint. -/
instance presheafPushforward_isRightAdjointGeneral (f : RingedToposSiteHom X Y) :
    (PresheafOfModules.pushforward.{w} f.fSharpRing.hom).IsRightAdjoint :=
  PresheafOfModules.isRightAdjoint_pushforward_of_essentiallySmall.{w}
    (F := f.u) (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
    (S := (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) f.fSharpPresheaf

/-- The pullback of sheaves of modules is a left adjoint. -/
instance isLeftAdjoint_pullbackToposGeneral (f : RingedToposSiteHom X Y) :
    f.pullbackToposGeneral.IsLeftAdjoint :=
  f.pullbackPushforwardAdjunctionToposGeneral.isLeftAdjoint

/-- The pullback of sheaves of modules is additive. -/
instance pullbackToposGeneral_additive (f : RingedToposSiteHom X Y) :
    f.pullbackToposGeneral.Additive :=
  Adjunction.left_adjoint_additive f.pullbackPushforwardAdjunctionToposGeneral

end AlgebraicGeometry.RingedToposSiteHom

end
