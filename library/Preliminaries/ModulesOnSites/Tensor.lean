/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Tensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# The tensor product of presheaves of modules over a sheaf of rings

## Main definitions

* `AlgebraicGeometry.SheafOfModules.associatedRingMap`: the morphism of presheaves of rings of a
  morphism from a presheaf to a sheaf of commutative rings.
* `AlgebraicGeometry.SheafOfModules.monoidalCategoryAssociatedRing`: the monoidal structure on
  presheaves of modules over a sheaf of commutative rings.

## References

* [Stacks, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w w'

namespace AlgebraicGeometry.SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The morphism of presheaves of rings underlying a morphism from a presheaf to a sheaf of
commutative rings. -/
abbrev associatedRingMap {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    {Osharp : Sheaf J CommRingCat.{w}} (a : O ⟶ Osharp.obj) :
    O ⋙ forget₂ CommRingCat.{w} RingCat.{w} ⟶ (DCAG.SheafOfModules.Tensor.ringSheaf Osharp).obj :=
  Functor.whiskerRight a (forget₂ CommRingCat.{w} RingCat.{w})

/-- The objectwise tensor product of presheaves of modules over a sheaf of commutative rings, as a
monoidal structure. -/
noncomputable instance monoidalCategoryAssociatedRing
    (Osharp : Sheaf J CommRingCat.{w}) :
    MonoidalCategory (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := Osharp.obj)

end AlgebraicGeometry.SheafOfModules
