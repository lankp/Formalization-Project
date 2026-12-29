/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedReduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GermPropertyAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Smooth.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleStalkPointDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedChart

/-!
# Weakly associated points of a reduced algebraic space

The weakly associated points of a reduced algebraic space are exactly its points of
codimension zero, that is the points at which the local ring has Krull dimension zero.

## Main definitions

* `DCAG.unitModuleStalkLargeEquiv`: the stalk at a point of a site of a sheaf of commutative
  rings, viewed as a sheaf of modules over itself, is the stalk of that sheaf of rings.

## Implementation notes

Reducedness of the algebraic space is `AlgebraicGeometry.Space.HasEtaleLocalProperty` at
reducedness of schemes, which is Stacks 03E6, and the codimension-zero condition is the
vanishing of `AlgebraicGeometry.Space.localRingDimension` of Stacks 04NA.

The argument is pointwise at a geometric point and passes through no étale scheme chart. Weak
association is read on the stalks at the point of the small étale site by
`AlgebraicGeometry.Space.isWeaklyAssociatedPoint_iff_moduleStalkLarge`, so no extension of
scalars to the étale local ring is involved; there the module is the structure sheaf itself,
whose stalk is the stalk of the sheaf of rings by `DCAG.unitModuleStalkLargeEquiv`. The
remaining content is ring-theoretic: over a reduced ring the weakly associated primes are the
minimal primes, which is Stacks 0EMA, so over a reduced local ring the maximal ideal is weakly
associated exactly when it is the only prime.

Reducedness of the étale local ring at a geometric point comes from reducedness of the space
through its local rings, by Stacks 0BGS and Stacks 0E01, and is transported to the stalk at the
point of the site along `AlgebraicGeometry.Space.pointStalkRingEquiv`, which also matches the
two Krull dimensions.

`DCAG.unitModuleStalkLargeEquiv` is built from the germ maps of the sheaf of rings through
`DCAG.moduleStalkLargeDescOfCompatibleFamily`; it is bijective because germs are jointly
surjective on both sides and a germ vanishes exactly when its section dies on a refinement.

## References

* [Stacks Project, Tag 0EN1](https://stacks.math.columbia.edu/tag/0EN1)
* [Stacks Project, Tag 0EMA](https://stacks.math.columbia.edu/tag/0EMA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t

/-! ### The stalk of a sheaf of rings as a module over itself -/

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

/-- The germ maps of a sheaf of commutative rings, read as a family of additive maps out of
the sections of that sheaf viewed as a sheaf of modules over itself. -/
noncomputable def unitStalkFamily (U : C) (x : p.fiber.obj U) :
    (SheafOfModules.unit (commRingSheafToRingSheaf O)).val.obj (op U) →+
      ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) :=
  (p.toPresheafFiber U x O.obj).hom.toAddMonoidHom

omit [LocallySmall.{w} C] in
/-- The germ maps of a sheaf of commutative rings are compatible with restriction. -/
theorem unitStalkFamily_w ⦃U V : C⦄ (f : U ⟶ V) (x : p.fiber.obj U)
    (s : (SheafOfModules.unit (commRingSheafToRingSheaf O)).val.obj (op V)) :
    unitStalkFamily p O U x
        ((SheafOfModules.unit (commRingSheafToRingSheaf O)).val.map f.op s) =
      unitStalkFamily p O V (p.fiber.map f x) s :=
  p.toPresheafFiber_w_apply f x O.obj s

/-- The additive map from the stalk of a sheaf of commutative rings viewed as a module over
itself to the stalk of that sheaf of rings, descended from the germ maps. -/
noncomputable def unitModuleStalkLargeHom :
    moduleStalkLarge.{w} p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) →+
      ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) :=
  moduleStalkLargeDescOfCompatibleFamily p O _ (unitStalkFamily p O) (unitStalkFamily_w p O)

/-- The descended map sends the germ of a regular function to the germ of the same function in
the stalk of the sheaf of rings. -/
theorem unitModuleStalkLargeHom_germ (U : C) (x : p.fiber.obj U)
    (s : (SheafOfModules.unit (commRingSheafToRingSheaf O)).val.obj (op U)) :
    unitModuleStalkLargeHom p O
        (moduleStalkLargeGerm p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) U x s) =
      p.toPresheafFiber U x O.obj s :=
  moduleStalkLargeDescOfCompatibleFamily_germ p O _ (unitStalkFamily p O)
    (unitStalkFamily_w p O) U x s

/-- The descended map is linear over the stalk of the sheaf of rings. -/
theorem unitModuleStalkLargeHom_smul
    (r : ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj))
    (z : moduleStalkLarge.{w} p O (SheafOfModules.unit (commRingSheafToRingSheaf O))) :
    unitModuleStalkLargeHom p O (r • z) = r • unitModuleStalkLargeHom p O z :=
  moduleStalkLargeDescOfCompatibleFamily_smul p O _ (unitStalkFamily p O)
    (unitStalkFamily_w p O) (RingHom.id _)
    (fun U x a s => map_mul (p.toPresheafFiber U x O.obj).hom a s) r z

/-- The descended map is injective: a germ of a regular function which vanishes in the stalk of
the sheaf of rings already vanishes on a refinement of its neighbourhood. -/
theorem unitModuleStalkLargeHom_injective :
    Function.Injective (unitModuleStalkLargeHom p O) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨U, x, s, rfl⟩ := moduleStalkLargeGerm_jointly_surjective p O
    (SheafOfModules.unit (commRingSheafToRingSheaf O)) z
  rw [unitModuleStalkLargeHom_germ] at hz
  have hz' : p.toPresheafFiber U x O.obj s = p.toPresheafFiber U x O.obj 0 := by
    rw [hz, map_zero]
  obtain ⟨V, f, y, hy, hfs⟩ := (p.toPresheafFiber_eq_iff' (P := O.obj) U x s 0).mp hz'
  have hgerm := moduleStalkLargeGerm_w p O
    (SheafOfModules.unit (commRingSheafToRingSheaf O)) f y s
  rw [hy] at hgerm
  have h0 : (SheafOfModules.unit (commRingSheafToRingSheaf O)).val.map f.op s = 0 :=
    hfs.trans (map_zero (ConcreteCategory.hom (O.obj.map f.op)))
  rw [← hgerm, h0]
  exact map_zero _

/-- The descended map is surjective: every germ in the stalk of the sheaf of rings is the germ
of a regular function. -/
theorem unitModuleStalkLargeHom_surjective :
    Function.Surjective (unitModuleStalkLargeHom p O) := by
  intro r
  obtain ⟨U, x, a, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := O.obj) r
  exact ⟨moduleStalkLargeGerm p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) U x a,
    unitModuleStalkLargeHom_germ p O U x a⟩

/-- The descent of the germ maps, as a linear map over the stalk of the sheaf of rings. -/
noncomputable def unitModuleStalkLargeLinearMap :
    (moduleStalkLarge.{w} p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) : Type w) →ₗ[
        ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj)]
      ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) where
  toFun := unitModuleStalkLargeHom p O
  map_add' := (unitModuleStalkLargeHom p O).map_add
  map_smul' := unitModuleStalkLargeHom_smul p O

/-- **The stalk of a sheaf of commutative rings as a module over itself is the stalk of that
sheaf of rings.** For a point `p` of a site and a sheaf of commutative rings `O`, the stalk at
`p` of `O` viewed as a sheaf of modules over itself is `O_p` as a module over itself. -/
noncomputable def unitModuleStalkLargeEquiv :
    (moduleStalkLarge.{w} p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) : Type w) ≃ₗ[
        ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj)]
      ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) :=
  LinearEquiv.ofBijective (unitModuleStalkLargeLinearMap p O)
    ⟨unitModuleStalkLargeHom_injective p O, unitModuleStalkLargeHom_surjective p O⟩

end DCAG

end
