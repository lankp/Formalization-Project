/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/GaloisDescent/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.PicardSchemesOfCurves.Group
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pullback on Picard groups

A morphism `f : X ⟶ Y` of ringed spaces induces a homomorphism `f^* : Pic(Y) → Pic(X)` that sends
the class of an invertible module `L` to the class of `f^* L`. It is compatible with identities and
composites.

## Main definitions

* `DCAG.Picard.ofRingedSpace`, `DCAG.Picard.ofScheme`: the Picard group of a ringed space and of a
  scheme.
* `DCAG.Picard.picardRepresentative`: an invertible module in a given class.
* `DCAG.Picard.pullbackClass`, `DCAG.Picard.pullbackClassHom`: the pullback as a map and as a
  homomorphism, with `DCAG.Picard.schemePullbackClass` and `DCAG.Picard.schemePullbackClassHom` for
  morphisms of schemes.

## Main results

* `DCAG.Picard.pullbackClass_classOf`: the class of `L` is sent to the class of `f^* L`.
* `DCAG.Picard.pullbackClass_add`, `DCAG.Picard.pullbackClass_id`, `DCAG.Picard.pullbackClass_comp`:
  the pullback is additive and functorial.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

open DCAG.SheafOfModules (IsInvertible InvertibleModules PicardGroup tensorProduct_isInvertible
  picardClass picardClassEquiv picardClass_eq_iff picardClass_tensorSheaf)

open RingedSpaceModuleAdjunction (modulePullback structureSheafHom modulePushforward_isRightAdjoint)

open DCAG.RingedSpace (pullbackFunctor)

universe u

namespace DCAG.RingedSpace

/-- The structure sheaf of a ringed space is a sheaf of not necessarily commutative rings. It is an
abbreviation, since the Picard group depends on it. -/
abbrev structureIsSheaf (X : RingedSpace.{u, u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X.carrier)
      (ringPresheaf X.presheaf) :=
  Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) X.IsSheaf

/-- The pullback of an invertible module along a morphism of ringed spaces is invertible. -/
theorem modulePullback_isInvertible_of {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      (structureIsSheaf Y)))
    (hL : IsInvertible Y.presheaf (structureIsSheaf Y) L) :
    IsInvertible X.presheaf (structureIsSheaf X) ((pullbackFunctor f).obj L) :=
  @modulePullback_isInvertible X Y f L hL

end DCAG.RingedSpace

namespace DCAG.Picard

open DCAG.RingedSpace (structureIsSheaf modulePullback_isInvertible_of comparisonBifunctorIso
  pullbackFunctor)

/-- The Picard group of a ringed space `X`: the isomorphism classes of invertible `𝒪_X`-modules with
the tensor product. It is an abbreviation, so that the results on `PicardGroup` apply. -/
abbrev ofRingedSpace (X : RingedSpace.{u, u}) : Type (u + 1) :=
  PicardGroup X.presheaf (structureIsSheaf X)

/-- The Picard group of a scheme. It is an abbreviation, so that the results on `PicardGroup`
apply. -/
abbrev ofScheme (X : Scheme.{u}) : Type (u + 1) := ofRingedSpace X.toRingedSpace

variable {X Y Z : RingedSpace.{u, u}}

/-- An invertible module in a given Picard class. -/
def picardRepresentative (X : RingedSpace.{u, u}) (x : ofRingedSpace X) :
    InvertibleModules X.presheaf (structureIsSheaf X) :=
  (fromSkeleton (InvertibleModules X.presheaf (structureIsSheaf X))).obj
    ((picardClassEquiv X.presheaf (structureIsSheaf X)).symm x)

/-- The class of `picardRepresentative X x` is `x`. -/
@[simp]
theorem classOf_picardRepresentative (X : RingedSpace.{u, u}) (x : ofRingedSpace X) :
    picardClass X.presheaf (structureIsSheaf X) (picardRepresentative X x).obj
      (picardRepresentative X x).property = x := by
  rw [picardClass]
  exact (congrArg (picardClassEquiv _ _) (toSkeleton_fromSkeleton_obj _)).trans
    (Equiv.apply_symm_apply _ _)

/-- The pullback `f^* : Pic(Y) → Pic(X)` along a morphism `f : X ⟶ Y`: the class of an invertible
module is sent to the class of its pullback. -/
@[ega "0 5.4.8" "more general"]
def pullbackClass (f : X ⟶ Y) : ofRingedSpace Y → ofRingedSpace X := fun x ↦
  picardClass X.presheaf (structureIsSheaf X)
    ((pullbackFunctor f).obj (picardRepresentative Y x).obj)
    (modulePullback_isInvertible_of f _ (picardRepresentative Y x).property)

/-- The pullback of the class of `L` is the class of `f^* L`. -/
theorem pullbackClass_classOf (f : X ⟶ Y)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
      (structureIsSheaf Y)))
    (hL : IsInvertible Y.presheaf (structureIsSheaf Y) L) :
    pullbackClass f (picardClass Y.presheaf (structureIsSheaf Y) L hL) =
      picardClass X.presheaf (structureIsSheaf X) ((pullbackFunctor f).obj L)
        (modulePullback_isInvertible_of f L hL) := by
  refine (picardClass_eq_iff _ _ _ _ _ _).2 ⟨(pullbackFunctor f).mapIso ?_⟩
  exact ((picardClass_eq_iff _ _ _ _ _ _).1
    (classOf_picardRepresentative Y (picardClass Y.presheaf (structureIsSheaf Y) L hL))).some

/-- The pullback of a class `x` is the class of an invertible module that is isomorphic to the
pullback of the module of `x`. -/
private theorem pullbackClass_eq_picardClass_of_iso (f : X ⟶ Y) (x : ofRingedSpace Y)
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
      (structureIsSheaf X)))
    (hM : IsInvertible X.presheaf (structureIsSheaf X) M)
    (e : (pullbackFunctor f).obj (picardRepresentative Y x).obj ≅ M) :
    pullbackClass f x = picardClass X.presheaf (structureIsSheaf X) M hM :=
  (picardClass_eq_iff _ _ _ _ _ _).2 ⟨e⟩

/-- The pullback on Picard groups is additive, since the pullback of modules commutes with the
tensor product. -/
theorem pullbackClass_add (f : X ⟶ Y) (x y : ofRingedSpace Y) :
    pullbackClass f (x + y) = pullbackClass f x + pullbackClass f y := by
  have hL := (picardRepresentative Y x).property
  have hN := (picardRepresentative Y y).property
  have hfL := modulePullback_isInvertible_of f _ hL
  have hfN := modulePullback_isInvertible_of f _ hN
  have hLN := @tensorProduct_isInvertible _ _ _ Y.presheaf (structureIsSheaf Y) _ _ _ _ hL hN
  have hfLN := @tensorProduct_isInvertible _ _ _ X.presheaf (structureIsSheaf X) _ _ _ _ hfL hfN
  rw [← classOf_picardRepresentative Y x, ← classOf_picardRepresentative Y y,
    picardClass_tensorSheaf _ _ _ _ hL hN hLN, pullbackClass_classOf f _ hLN,
    pullbackClass_classOf f _ hL, pullbackClass_classOf f _ hN,
    picardClass_tensorSheaf _ _ _ _ hfL hfN hfLN]
  exact (picardClass_eq_iff _ _ _ _ _ hfLN).2 ⟨(comparisonBifunctorIso f).app
    ((picardRepresentative Y x).obj, (picardRepresentative Y y).obj)⟩

/-- The pullback `f^* : Pic(Y) → Pic(X)` as a homomorphism of abelian groups. -/
def pullbackClassHom (f : X ⟶ Y) : ofRingedSpace Y →+ ofRingedSpace X :=
  AddMonoidHom.mk' (pullbackClass f) (pullbackClass_add f)

/-- The homomorphism `pullbackClassHom f` evaluates as the map `pullbackClass f`. -/
@[simp]
theorem pullbackClassHom_apply (f : X ⟶ Y) (x : ofRingedSpace Y) :
    pullbackClassHom f x = pullbackClass f x := rfl

/-- Pullback along the identity is the identity of the Picard group. -/
@[simp]
theorem pullbackClass_id (X : RingedSpace.{u, u}) (x : ofRingedSpace X) :
    pullbackClass (𝟙 X) x = x := by
  have e : modulePullback (𝟙 X) ≅ 𝟭 (SheafOfModules.{u} (structureSheafRing X)) :=
    let : (SheafOfModules.pushforward (structureSheafHom (𝟙 X))).IsRightAdjoint :=
      modulePushforward_isRightAdjoint (𝟙 X)
    SheafOfModules.pullbackId (structureSheafRing X)
  exact (pullbackClass_eq_picardClass_of_iso _ x _ _ (e.app _)).trans
    (classOf_picardRepresentative X x)

/-- Pullback along a composite is pullback along `g` followed by pullback along `f`. -/
theorem pullbackClass_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : ofRingedSpace Z) :
    pullbackClass f (pullbackClass g x) = pullbackClass (f ≫ g) x := by
  have e : modulePullback g ⋙ modulePullback f ≅ modulePullback (f ≫ g) :=
    let : (SheafOfModules.pushforward (structureSheafHom f)).IsRightAdjoint :=
      modulePushforward_isRightAdjoint f
    let : (SheafOfModules.pushforward (structureSheafHom g)).IsRightAdjoint :=
      modulePushforward_isRightAdjoint g
    let : (SheafOfModules.pushforward (structureSheafHom (f ≫ g))).IsRightAdjoint :=
      modulePushforward_isRightAdjoint (f ≫ g)
    SheafOfModules.pullbackComp (structureSheafHom g) (structureSheafHom f)
  exact (pullbackClass_classOf f _ _).trans
    (pullbackClass_eq_picardClass_of_iso (f ≫ g) x _ _ (e.symm.app _)).symm

section Schemes

variable {X Y Z : Scheme.{u}}

/-- The pullback on the Picard groups of schemes. It is an abbreviation, so that the results on
`pullbackClass` apply. -/
abbrev schemePullbackClass (f : X ⟶ Y) : ofScheme Y → ofScheme X :=
  pullbackClass f.toLRSHom.toShHom

/-- The pullback on the Picard groups of schemes as a homomorphism of abelian groups. It is an
abbreviation, so that the results on `pullbackClassHom` apply. -/
abbrev schemePullbackClassHom (f : X ⟶ Y) : ofScheme Y →+ ofScheme X :=
  pullbackClassHom f.toLRSHom.toShHom

/-- Pullback on the Picard groups of schemes is additive. -/
theorem schemePullbackClass_add (f : X ⟶ Y) (x y : ofScheme Y) :
    schemePullbackClass f (x + y) = schemePullbackClass f x + schemePullbackClass f y :=
  pullbackClass_add f.toLRSHom.toShHom x y

/-- Pullback along the identity of a scheme is the identity of its Picard group. -/
@[simp]
theorem schemePullbackClass_id (X : Scheme.{u}) (x : ofScheme X) :
    schemePullbackClass (𝟙 X) x = x :=
  pullbackClass_id X.toRingedSpace x

/-- Pullback along a composite of morphisms of schemes is pullback along `g` followed by
pullback along `f`. -/
theorem schemePullbackClass_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : ofScheme Z) :
    schemePullbackClass f (schemePullbackClass g x) = schemePullbackClass (f ≫ g) x :=
  pullbackClass_comp f.toLRSHom.toShHom g.toLRSHom.toShHom x

end Schemes

end DCAG.Picard

end
