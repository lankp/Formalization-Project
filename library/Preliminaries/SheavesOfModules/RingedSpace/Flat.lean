/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RingedSpace/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flat morphisms of ringed spaces and modules flat over the target

## Main definitions

* `AlgebraicGeometry.IsFlatAt`, `AlgebraicGeometry.IsFlat`: a morphism of ringed spaces is flat at a
  point, and at every point.
* `AlgebraicGeometry.IsFlatOverAt`, `AlgebraicGeometry.IsFlatOver`: a sheaf of modules on the source
  is flat over the target at a point, and at every point.

## References

* [Stacks Project, Tag 02N3](https://stacks.math.columbia.edu/tag/02N3)
* [Stacks Project, Tag 08KT](https://stacks.math.columbia.edu/tag/08KT)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism of ringed spaces is flat at `x` if its homomorphism of stalks at `x` is flat. -/
@[stacks 02N3 "flat at a point", ega "0 6.7.1" "f flat at x", stacks 01U3 "part (1)",
  stacks 0253 "(2) `f` flat at `x`, applied as `IsFlatAt f.toLRSHom.toShHom x`; this is flatness
of `f.stalkMap x` by `isFlatAt_iff_flat_stalkMap`"]
abbrev IsFlatAt {X Y : AlgebraicGeometry.RingedSpace.{u}} (f : X ⟶ Y) (x : X) :=
  (f.hom.stalkMap x).hom.Flat

/-- A morphism of ringed spaces is flat if it is flat at every point of its source. -/
@[stacks 02N3 "flat", ega "0 6.7.1" "f flat"]
abbrev IsFlat {X Y : AlgebraicGeometry.RingedSpace.{u}} (f : X ⟶ Y) : Prop :=
  ∀ x, IsFlatAt f x

/-- Let `f : X ⟶ Y` be a morphism of ringed spaces.  A sheaf of modules on `X` is flat over `Y` at
`x` if its stalk at `x` is flat over the stalk of `𝒪_Y` at `f x`. -/
@[stacks 08KT "part (1)", ega "0 6.7.1" "F f-flat at x", stacks 01U3 "part (2)",
  stacks 0253 "(1) `F` flat over `Y` at `x`, for a module `F` over a morphism `f`, applied as
`IsFlatOverAt f.toLRSHom.toShHom F x` to any `F : X.Modules`"]
noncomputable abbrev IsFlatOverAt {X Y : AlgebraicGeometry.RingedSpace.{u}}
    (f : X ⟶ Y)
    (F : SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf))
    (x : X) : Prop :=
  let M : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := F.val
  letI : Module (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) := inferInstance
  letI : Module (Y.presheaf.stalk (f.hom.base x))
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) :=
    Module.compHom _ (f.hom.stalkMap x).hom
  Module.Flat (Y.presheaf.stalk (f.hom.base x))
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x)

/-- A sheaf of modules on `X` is flat over `Y` if it is flat over `Y` at every point of `X`. -/
@[stacks 08KT "part (2)", ega "0 6.7.1" "F f-flat (all x)", stacks 01U3 "part (4)"]
abbrev IsFlatOver {X Y : AlgebraicGeometry.RingedSpace.{u}} (f : X ⟶ Y)
    (F : SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf)) : Prop :=
  ∀ x : X, IsFlatOverAt f F x

end AlgebraicGeometry
