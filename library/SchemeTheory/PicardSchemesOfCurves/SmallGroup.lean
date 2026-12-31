/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/SmallGroup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Mathlib.Algebra.Group.TransferInstance
public import Preliminaries.ModulesOnSites.Picard.EssentiallySmall.Invertible
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback

/-!
# The Picard group in the universe of the site

Let `O` be a sheaf of commutative rings on a site `(C, J)`. The Picard group
`DCAG.SheafOfModules.PicardGroup` is a set of isomorphism classes of sheaves, in a larger universe
than `C` and `O`, but it is small. This file gives an isomorphic group in the universe of `C`
and `O`, and the pullback homomorphisms between the Picard groups of ringed spaces and of schemes
in this form.

## Main definitions

* `DCAG.Picard.SmallPicardGroup`: the Picard group in the smaller universe, with the isomorphism
  `DCAG.Picard.smallPicardGroupAddEquiv` to `DCAG.SheafOfModules.PicardGroup`.
* `DCAG.Picard.smallOfRingedSpace`, `DCAG.Picard.smallOfScheme`: the case of a ringed space and of a
  scheme.
* `DCAG.Picard.smallPullbackClassHom`, `DCAG.Picard.smallSchemePullbackClassHom`: the pullback.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 040B](https://stacks.math.columbia.edu/tag/040B)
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
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The Picard group of `(C, J, O)` is `max u v w`-small. -/
instance instSmallPicardGroup : Small.{max u v w} (PicardGroup O hO) :=
  small_picardGroup O hO

/-- The Picard group of `(C, J, O)` in `Type (max u v w)`. -/
def SmallPicardGroup : Type (max u v w) := Shrink.{max u v w} (PicardGroup O hO)

/-- The bijection from the small Picard group to the Picard group. -/
def smallPicardGroupEquiv : SmallPicardGroup O hO ≃ PicardGroup O hO :=
  (equivShrink (PicardGroup O hO)).symm

/-- The small Picard group is an abelian group, by the bijection with the Picard group. -/
noncomputable instance instAddCommGroupSmallPicardGroup :
    AddCommGroup (SmallPicardGroup O hO) :=
  Equiv.addCommGroup (smallPicardGroupEquiv O hO)

/-- The isomorphism of abelian groups from the small Picard group to the Picard group. -/
def smallPicardGroupAddEquiv : SmallPicardGroup O hO ≃+ PicardGroup O hO :=
  Equiv.addEquiv (smallPicardGroupEquiv O hO)

/-- The isomorphism `smallPicardGroupAddEquiv` is the bijection `smallPicardGroupEquiv`. -/
@[simp]
theorem smallPicardGroupAddEquiv_apply (x : SmallPicardGroup O hO) :
    smallPicardGroupAddEquiv O hO x = smallPicardGroupEquiv O hO x :=
  rfl

end Site

section RingedSpace

/-- The Picard group of a ringed space, in `Type u`. It is an abbreviation, so that the results on
`SmallPicardGroup` apply. -/
abbrev smallOfRingedSpace (X : RingedSpace.{u, u}) : Type u :=
  SmallPicardGroup X.presheaf (structureIsSheaf X)

/-- The Picard group of a scheme, in `Type u`. It is an abbreviation, so that the results on
`SmallPicardGroup` apply. -/
abbrev smallOfScheme (X : Scheme.{u}) : Type u := smallOfRingedSpace X.toRingedSpace

variable {X Y Z : RingedSpace.{u, u}}

/-- The pullback homomorphism on the small Picard groups of ringed spaces. -/
def smallPullbackClassHom (f : X ⟶ Y) : smallOfRingedSpace Y →+ smallOfRingedSpace X :=
  ((smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X)).symm.toAddMonoidHom.comp
    (pullbackClassHom f)).comp (smallPicardGroupAddEquiv Y.presheaf (structureIsSheaf Y))

/-- The isomorphism `smallPicardGroupAddEquiv` commutes with the pullback. -/
@[simp]
theorem smallPicardGroupAddEquiv_smallPullbackClassHom (f : X ⟶ Y) (x : smallOfRingedSpace Y) :
    smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X) (smallPullbackClassHom f x) =
      pullbackClass f (smallPicardGroupAddEquiv Y.presheaf (structureIsSheaf Y) x) :=
  (smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X)).apply_symm_apply _

/-- The pullback along the identity is the identity of the small Picard group. -/
@[simp]
theorem smallPullbackClassHom_id (X : RingedSpace.{u, u}) (x : smallOfRingedSpace X) :
    smallPullbackClassHom (𝟙 X) x = x :=
  (smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X)).injective <| by
    rw [smallPicardGroupAddEquiv_smallPullbackClassHom, pullbackClass_id]

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem smallPullbackClassHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : smallOfRingedSpace Z) :
    smallPullbackClassHom f (smallPullbackClassHom g x) = smallPullbackClassHom (f ≫ g) x :=
  (smallPicardGroupAddEquiv X.presheaf (structureIsSheaf X)).injective <| by
    rw [smallPicardGroupAddEquiv_smallPullbackClassHom,
      smallPicardGroupAddEquiv_smallPullbackClassHom,
      smallPicardGroupAddEquiv_smallPullbackClassHom, pullbackClass_comp]

end RingedSpace

section Schemes

variable {X Y Z : Scheme.{u}}

/-- The pullback homomorphism on the small Picard groups of schemes. It is an abbreviation, so that
the results on `smallPullbackClassHom` apply. -/
abbrev smallSchemePullbackClassHom (f : X ⟶ Y) : smallOfScheme Y →+ smallOfScheme X :=
  smallPullbackClassHom f.toLRSHom.toShHom

/-- The pullback along the identity of a scheme is the identity of its small Picard group. -/
@[simp]
theorem smallSchemePullbackClassHom_id (X : Scheme.{u}) (x : smallOfScheme X) :
    smallSchemePullbackClassHom (𝟙 X) x = x :=
  smallPullbackClassHom_id X.toRingedSpace x

/-- The pullback along a composite of morphisms of schemes is the composite of the pullbacks. -/
theorem smallSchemePullbackClassHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : smallOfScheme Z) :
    smallSchemePullbackClassHom f (smallSchemePullbackClassHom g x) =
      smallSchemePullbackClassHom (f ≫ g) x :=
  smallPullbackClassHom_comp f.toLRSHom.toShHom g.toLRSHom.toShHom x

end Schemes

end DCAG.Picard

end
