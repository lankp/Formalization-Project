/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/SmallGroup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Group.TransferInstance
public import Preliminaries.ModulesOnSites.Picard.EssentiallySmall.Invertible
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback

/-!
# The Picard group at the universe of the isomorphism classes

Let `O` be a sheaf of commutative rings on a site `(C, J)`, with `C : Type u` a category with
morphisms in `Type v` and module sections in `Type w`.
`DCAG.SheafOfModules.PicardGroup` realizes the Picard group of Tag 01CX as the skeleton of the
category of invertible `O`-modules, which places
it in `Type (max u v (w + 1))`: the carrier is a type of *objects* of that category, and those
have sections in `Type w`.

Tag 040B says the isomorphism classes nonetheless form a set of size `max u v w`
(`DCAG.SheafOfModules.essentiallySmall_isInvertible`), so the Picard group *is* `max u v w`-
small (`DCAG.Picard.small_picardGroup`). This file takes the consequence: it transports the
Picard group along `equivShrink` onto `DCAG.Picard.SmallPicardGroup`, a type of the smaller
universe `max u v w`, with the group structure and the identification with the isomorphism
classes carried across.

The essential input is Tag 040B. The point is the *universe* `max u v w` — which, for a ringed
space or a scheme with `u = v = w`, is `Type u` rather than `Type (u + 1)`. The two realizations
are identified by `DCAG.Picard.smallPicardGroupAddEquiv`, an isomorphism of abelian groups, so
every result about `DCAG.SheafOfModules.PicardGroup` transfers, and in particular pullback
descends (`DCAG.Picard.smallPullbackClassHom`, `DCAG.Picard.smallSchemePullbackClassHom`).

## Main definitions

* `DCAG.Picard.SmallPicardGroup` — the Picard group of `(C, J, O)` in `Type (max u v w)`.
* `DCAG.Picard.smallPicardGroupAddEquiv` — its identification with
  `DCAG.SheafOfModules.PicardGroup` as an abelian group.
* `DCAG.Picard.smallOfRingedSpace`, `DCAG.Picard.smallOfScheme` — the same for a ringed
  space and for a scheme, in `Type u`.
* `DCAG.Picard.smallPullbackClassHom`, `DCAG.Picard.smallSchemePullbackClassHom` — pullback
  on the small Picard groups, as a homomorphism of abelian groups.

## Implementation notes

**Why a transport and not a second construction.** The group could instead be built directly as
`Additive (Shrink (Skeleton (InvertibleModules O hO)))`, re-deriving the group law on the shrunk
type. Transporting the finished `DCAG.SheafOfModules.PicardGroup` is strictly better: the
group law is not re-derived, and `smallPicardGroupAddEquiv` makes the whole of the existing
Picard development — `picardClass_eq_iff`, `picardClass_tensorSheaf`, `pullbackClass` and the
Galois action — available at the smaller universe without restating any of it.

**No second bundled structure.** `DCAG.Picard.PicardGroupData` fixes
`carrier : Type (max u v (w + 1))` in its signature, so the small carrier does not inhabit it.
Rather than coin a parallel structure, the four pieces of data that structure bundles are
supplied here as separate declarations — `SmallPicardGroup`, `smallClassEquiv`,
`instAddCommGroupSmallPicardGroup` and `smallClassEquiv_tensor`.

**No `@[stacks]` attribute.** Tag 01CX is carried by `DCAG.SheafOfModules.PicardGroup` and
Tag 040B by `DCAG.SheafOfModules.essentiallySmall_isInvertible`; nothing here is the content
of either.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 040B](https://stacks.math.columbia.edu/tag/040B)
* [Stacks Project, Tag 01CW](https://stacks.math.columbia.edu/tag/01CW)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

open DCAG.SheafOfModules (IsInvertible InvertibleModules PicardGroup picardClass
  picardClass_eq_iff picardClass_tensorSheaf)

open DCAG.RingedSpace (structureIsSheaf)

universe v u w

namespace DCAG.Picard

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Tag 040B, as an instance: the Picard group of `(C, J, O)` is `max u v w`-small. -/
instance instSmallPicardGroup : Small.{max u v w} (PicardGroup O hO) :=
  small_picardGroup O hO

/-- The Picard group of `(C, J, O)` in `Type (max u v w)`: the isomorphism classes of invertible
sheaves of `O`-modules, read at the universe of the classes themselves rather than at that of
the sheaves. -/
def SmallPicardGroup : Type (max u v w) := Shrink.{max u v w} (PicardGroup O hO)

/-- The small Picard group is in bijection with the Picard group. -/
def smallPicardGroupEquiv : SmallPicardGroup O hO ≃ PicardGroup O hO :=
  (equivShrink (PicardGroup O hO)).symm

/-- The abelian group structure on the small Picard group transported from the Picard group. -/
noncomputable instance instAddCommGroupSmallPicardGroup :
    AddCommGroup (SmallPicardGroup O hO) :=
  Equiv.addCommGroup (smallPicardGroupEquiv O hO)

/-- The small Picard group is isomorphic to the Picard group as an abelian group. -/
def smallPicardGroupAddEquiv : SmallPicardGroup O hO ≃+ PicardGroup O hO :=
  Equiv.addEquiv (smallPicardGroupEquiv O hO)

/-- The additive equivalence `smallPicardGroupAddEquiv` acts as the bijection
`smallPicardGroupEquiv`. -/
@[simp]
theorem smallPicardGroupAddEquiv_apply (x : SmallPicardGroup O hO) :
    smallPicardGroupAddEquiv O hO x = smallPicardGroupEquiv O hO x :=
  rfl

end Site

section RingedSpace

/-- The Picard group of a ringed space, in `Type u`. -/
abbrev smallOfRingedSpace (X : RingedSpace.{u, u}) : Type u :=
  SmallPicardGroup X.presheaf (structureIsSheaf X)

/-- The Picard group of a scheme, in `Type u`. -/
abbrev smallOfScheme (X : Scheme.{u}) : Type u := smallOfRingedSpace X.toRingedSpace

variable {X Y Z : RingedSpace.{u, u}}

/-- Pullback on the small Picard groups of ringed spaces, as a homomorphism of abelian groups:
the pullback of `DCAG.Picard.pullbackClassHom` conjugated by
`DCAG.Picard.smallPicardGroupAddEquiv`. -/
def smallPullbackClassHom (f : X ⟶ Y) : smallOfRingedSpace Y →+ smallOfRingedSpace X :=
  ((smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X)).symm.toAddMonoidHom.comp
    (pullbackClassHom f)).comp (smallPicardGroupAddEquiv Y.presheaf (structureIsSheaf Y))

/-- Under `smallPicardGroupAddEquiv`, small pullback corresponds to `pullbackClass`. -/
@[simp]
theorem smallPicardGroupAddEquiv_smallPullbackClassHom (f : X ⟶ Y) (x : smallOfRingedSpace Y) :
    smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X) (smallPullbackClassHom f x) =
      pullbackClass f (smallPicardGroupAddEquiv Y.presheaf (structureIsSheaf Y) x) :=
  (smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X)).apply_symm_apply _

/-- Small pullback sends `x` to `y` as soon as `pullbackClass` does after transport to the Picard
group. -/
private theorem smallPullbackClassHom_eq_of_pullbackClass_eq (f : X ⟶ Y) (x : smallOfRingedSpace Y)
    (y : smallOfRingedSpace X)
    (h : pullbackClass f (smallPicardGroupAddEquiv Y.presheaf (structureIsSheaf Y) x) =
      smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X) y) :
    smallPullbackClassHom f x = y :=
  (smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X)).injective
    ((smallPicardGroupAddEquiv_smallPullbackClassHom f x).trans h)

/-- Pullback along the identity of a ringed space is the identity of its small Picard group. -/
@[simp]
theorem smallPullbackClassHom_id (X : RingedSpace.{u, u}) (x : smallOfRingedSpace X) :
    smallPullbackClassHom (𝟙 X) x = x :=
  smallPullbackClassHom_eq_of_pullbackClass_eq _ _ _ (pullbackClass_id X _)

/-- Pullback along a composite is pullback along `g` followed by pullback along `f`. -/
theorem smallPullbackClassHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : smallOfRingedSpace Z) :
    smallPullbackClassHom f (smallPullbackClassHom g x) = smallPullbackClassHom (f ≫ g) x := by
  refine smallPullbackClassHom_eq_of_pullbackClass_eq f _ _ ?_
  rw [smallPicardGroupAddEquiv_smallPullbackClassHom,
    smallPicardGroupAddEquiv_smallPullbackClassHom]
  exact pullbackClass_comp f g _

end RingedSpace

section Schemes

variable {X Y Z : Scheme.{u}}

/-- Pullback on the small Picard groups of schemes, as a homomorphism of abelian groups. -/
abbrev smallSchemePullbackClassHom (f : X ⟶ Y) : smallOfScheme Y →+ smallOfScheme X :=
  smallPullbackClassHom f.toLRSHom.toShHom

/-- Pullback along the identity of a scheme is the identity of its small Picard group. -/
@[simp]
theorem smallSchemePullbackClassHom_id (X : Scheme.{u}) (x : smallOfScheme X) :
    smallSchemePullbackClassHom (𝟙 X) x = x :=
  smallPullbackClassHom_id X.toRingedSpace x

/-- Pullback along a composite of morphisms of schemes is pullback along `g` followed by
pullback along `f`. -/
theorem smallSchemePullbackClassHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : smallOfScheme Z) :
    smallSchemePullbackClassHom f (smallSchemePullbackClassHom g x) =
      smallSchemePullbackClassHom (f ≫ g) x :=
  smallPullbackClassHom_comp f.toLRSHom.toShHom g.toLRSHom.toShHom x

end Schemes

end DCAG.Picard

end
