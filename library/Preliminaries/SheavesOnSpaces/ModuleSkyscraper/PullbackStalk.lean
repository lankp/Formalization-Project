/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleSkyscraper/PullbackStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.ModuleSkyscraper.Basic

/-!
# The stalks of the pullback of a sheaf of modules

Let `f : X ⟶ Y` be a continuous map, `φ : 𝒪_Y ⟶ f_* 𝒪_X` a morphism of sheaves of rings and `x` a
point of `X`.

## Main definitions

* `DCAG.ModuleSkyscraper.stalkRingMap`: the map `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}`.
* `DCAG.ModuleSkyscraper.pushforwardSkyscraperIso`: the direct image of the skyscraper sheaf of a
  module at `x` is its skyscraper sheaf at `f(x)`.
* `DCAG.ModuleSkyscraper.pullbackStalkIsoOfAdjunction`: `(f^* A)_x ≅ L(A_{f(x)})`, naturally in
  `A`, for a left adjoint `L` of the restriction of scalars along `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}`.
* `DCAG.ModuleSkyscraper.ringedSpacePullbackStalkIso`: the same for a morphism of ringed spaces.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

universe u

namespace DCAG.ModuleSkyscraper

section Site

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  (OX : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  (OY : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) RingCat.{u})
  (φ : OY ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj OX)
  (x : X)

/-- The map `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}` given by `φ`. -/
def stalkRingMap : Stalk OY (f x) ⟶ Stalk OX x :=
  (TopCat.Presheaf.stalkFunctor RingCat.{u} (f x)).map φ.hom ≫
    TopCat.Presheaf.stalkPushforward RingCat.{u} f OX.obj x

/-- The map `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}` sends the germ of `r` to the germ of `φ(r)`. -/
lemma stalkRingMap_germ (V : Opens Y) (h : f x ∈ V) (r : OY.obj.obj (op V)) :
    (stalkRingMap f OX OY φ x).hom (germ OY (f x) V h r) =
      germ OX x ((Opens.map f).obj V) h (φ.hom.app (op V) r) :=
  (congrArg (TopCat.Presheaf.stalkPushforward RingCat.{u} f OX.obj x).hom
      (TopCat.Presheaf.stalkFunctor_map_germ_apply (C := RingCat.{u}) V (f x) h φ.hom r)).trans
    (TopCat.Presheaf.stalkPushforward_germ_apply RingCat.{u} f OX.obj V x h
      (φ.hom.app (op V) r))

/-- The module `M` over `𝒪_{X,x}` as a module over `𝒪_{Y,f(x)}`. It is an abbreviation, so that the
instances on the restriction of scalars apply. -/
abbrev restrictedValue (M : ModuleCat.{u} (Stalk OX x)) : ModuleCat.{u} (Stalk OY (f x)) :=
  (ModuleCat.restrictScalars (stalkRingMap f OX OY φ x).hom).obj M

variable (M : ModuleCat.{u} (Stalk OX x))

/-- The direct image of the skyscraper sheaf of `M` at `x` and the skyscraper sheaf of `M` at `f(x)`
have the same sections over `V`, by a linear equivalence. -/
def compAppEquiv (V : (Opens Y)ᵒᵖ) :
    ((PresheafOfModules.pushforward φ.hom).obj (presheafObj OX x M)).obj V ≃ₗ[OY.obj.obj V]
      (presheafObj OY (f x) (restrictedValue f OX OY φ x M)).obj V where
  toFun s := s
  map_add' _ _ := rfl
  map_smul' r s := by
    funext h
    exact congrArg (· • s h) (stalkRingMap_germ f OX OY φ x (unop V) h.down r).symm
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl

/-- The direct image of the skyscraper sheaf of `M` at `x` and the skyscraper sheaf of `M` at `f(x)`
have isomorphic modules of sections over `V`. -/
def compApp (V : (Opens Y)ᵒᵖ) :
    ((PresheafOfModules.pushforward φ.hom).obj (presheafObj OX x M)).obj V ≅
      (presheafObj OY (f x) (restrictedValue f OX OY φ x M)).obj V :=
  LinearEquiv.toModuleIso (compAppEquiv f OX OY φ x M V)

/-- The direct image of the skyscraper presheaf of `M` at `x` is the skyscraper presheaf of `M` at
`f(x)`. -/
def compPresheafIso :
    (PresheafOfModules.pushforward φ.hom).obj (presheafObj OX x M) ≅
      presheafObj OY (f x) (restrictedValue f OX OY φ x M) :=
  PresheafOfModules.isoMk (compApp f OX OY φ x M) (fun {_ _} i ↦ by ext s; funext h; rfl)

variable {M}

/-- The direct image of the skyscraper sheaf of `M` at `x` is the skyscraper sheaf of `M` at `f(x)`,
naturally in `M`. -/
def pushforwardSkyscraperIso :
    functor OX x ⋙ SheafOfModules.pushforward φ ≅
      ModuleCat.restrictScalars (stalkRingMap f OX OY φ x).hom ⋙ functor OY (f x) :=
  NatIso.ofComponents
    (fun M ↦ (SheafOfModules.fullyFaithfulForget OY).preimageIso (compPresheafIso f OX OY φ x M))
    (fun {M N} g ↦ by ext V s; funext h; rfl)

/-- Let `L` be left adjoint to the restriction of scalars along `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}`. Then `(f^*
A)_x ≅ L(A_{f(x)})`, naturally in `A`. -/
def pullbackStalkIsoOfAdjunction {L : ModuleCat.{u} (Stalk OY (f x)) ⥤ ModuleCat.{u} (Stalk OX x)}
    (adjL : L ⊣ ModuleCat.restrictScalars (stalkRingMap f OX OY φ x).hom) :
    SheafOfModules.pullback.{u} φ ⋙ AlgebraicGeometry.SheafOfModules.stalkFunctor OX x ≅
      AlgebraicGeometry.SheafOfModules.stalkFunctor OY (f x) ⋙ L :=
  ((conjugateIsoEquiv
      ((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).comp (adjunction OX x))
      ((adjunction OY (f x)).comp adjL)).symm
    (pushforwardSkyscraperIso f OX OY φ x)).symm

end Site

section RingedSpace

open RingedSpaceModuleAdjunction

variable {Z W : AlgebraicGeometry.RingedSpace.{u, u}} (g : Z ⟶ W) (z : Z.carrier)

/-- The map `𝒪_{W,g(z)} ⟶ 𝒪_{Z,z}` of a morphism of ringed spaces `g`. It is an abbreviation, so
that the lemmas on `stalkRingMap` apply. -/
abbrev ringedSpaceStalkRingMap :
    Stalk (structureSheafRing W) (g.hom.base z) ⟶ Stalk (structureSheafRing Z) z :=
  stalkRingMap g.hom.base (structureSheafRing Z) (structureSheafRing W) (structureSheafHom g) z

/-- Let `g` be a morphism of ringed spaces and `L` left adjoint to the restriction of scalars along
`𝒪_{W,g(z)} ⟶ 𝒪_{Z,z}`. Then `(g^* A)_z ≅ L(A_{g(z)})`, naturally in `A`. -/
def ringedSpacePullbackStalkIso
    {L : ModuleCat.{u} (Stalk (structureSheafRing W) (g.hom.base z)) ⥤
      ModuleCat.{u} (Stalk (structureSheafRing Z) z)}
    (adjL : L ⊣ ModuleCat.restrictScalars (ringedSpaceStalkRingMap g z).hom) :
    modulePullback g ⋙ AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing Z) z ≅
      AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing W) (g.hom.base z) ⋙ L :=
  pullbackStalkIsoOfAdjunction g.hom.base (structureSheafRing Z) (structureSheafRing W)
    (structureSheafHom g) z adjL

end RingedSpace

end DCAG.ModuleSkyscraper
