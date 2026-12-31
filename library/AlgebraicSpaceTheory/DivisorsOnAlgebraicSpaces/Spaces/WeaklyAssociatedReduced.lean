/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedReduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleStalkPointDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage

/-!
# The stalk of a sheaf of rings as a module over itself

## Main definitions

* `DCAG.unitModuleStalkLargeEquiv`: the stalk of a sheaf of commutative rings at a point of a site,
  as a sheaf of modules over itself, is the stalk as a sheaf of rings.

## References

* [Stacks Project, Tag 0EN1](https://stacks.math.columbia.edu/tag/0EN1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v w t

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

/-- The germ maps of a sheaf of commutative rings, as additive maps out of the sections of the sheaf
as a module over itself. -/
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

/-- The additive map from the stalk of a sheaf of commutative rings as a module over itself to its
stalk as a sheaf of rings. -/
noncomputable def unitModuleStalkLargeHom :
    moduleStalkLarge.{w} p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) →+
      ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) :=
  moduleStalkLargeDescOfCompatibleFamily p O _ (unitStalkFamily p O) (unitStalkFamily_w p O)

/-- The map `unitModuleStalkLargeHom` takes the germ of a section to its germ. -/
theorem unitModuleStalkLargeHom_germ (U : C) (x : p.fiber.obj U)
    (s : (SheafOfModules.unit (commRingSheafToRingSheaf O)).val.obj (op U)) :
    unitModuleStalkLargeHom p O
        (moduleStalkLargeGerm p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) U x s) =
      p.toPresheafFiber U x O.obj s :=
  moduleStalkLargeDescOfCompatibleFamily_germ p O _ (unitStalkFamily p O)
    (unitStalkFamily_w p O) U x s

/-- The map `unitModuleStalkLargeHom` is linear over the stalk of the sheaf of rings. -/
theorem unitModuleStalkLargeHom_smul
    (r : ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj))
    (z : moduleStalkLarge.{w} p O (SheafOfModules.unit (commRingSheafToRingSheaf O))) :
    unitModuleStalkLargeHom p O (r • z) = r • unitModuleStalkLargeHom p O z :=
  moduleStalkLargeDescOfCompatibleFamily_smul p O _ (unitStalkFamily p O)
    (unitStalkFamily_w p O) (RingHom.id _)
    (fun U x a s ↦ map_mul (p.toPresheafFiber U x O.obj).hom a s) r z

/-- The map `unitModuleStalkLargeHom` is injective. -/
theorem unitModuleStalkLargeHom_injective :
    Function.Injective (unitModuleStalkLargeHom p O) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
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

/-- The map `unitModuleStalkLargeHom` is surjective. -/
theorem unitModuleStalkLargeHom_surjective :
    Function.Surjective (unitModuleStalkLargeHom p O) := by
  intro r
  obtain ⟨U, x, a, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := O.obj) r
  exact ⟨moduleStalkLargeGerm p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) U x a,
    unitModuleStalkLargeHom_germ p O U x a⟩

/-- The map `unitModuleStalkLargeHom` as a linear map. -/
noncomputable def unitModuleStalkLargeLinearMap :
    (moduleStalkLarge.{w} p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) : Type w) →ₗ[
        ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj)]
      ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) where
  toFun := unitModuleStalkLargeHom p O
  map_add' := (unitModuleStalkLargeHom p O).map_add
  map_smul' := unitModuleStalkLargeHom_smul p O

/-- The stalk of a sheaf of commutative rings `O` at a point `p` of a site, as a module over itself,
is `O_p`. -/
noncomputable def unitModuleStalkLargeEquiv :
    (moduleStalkLarge.{w} p O (SheafOfModules.unit (commRingSheafToRingSheaf O)) : Type w) ≃ₗ[
        ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj)]
      ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) :=
  LinearEquiv.ofBijective (unitModuleStalkLargeLinearMap p O)
    ⟨unitModuleStalkLargeHom_injective p O, unitModuleStalkLargeHom_surjective p O⟩

end DCAG

end
