/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/MorphismAssociatedPoints/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk

/-!
# Flatness of the structure sheaf

The structure sheaf of the source of a flat morphism of schemes is flat over the target.

## Main results

* `AlgebraicGeometry.isFlatOver_structureSheafModule`

## References

* [Stacks Project, Tag 08KT](https://stacks.math.columbia.edu/tag/08KT)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The structure sheaf of the source of a flat morphism is flat over the target. -/
theorem isFlatOver_structureSheafModule {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] :
    IsFlatOver f.toLRSHom.toShHom (structureSheafModule X) := by
  intro x
  let M : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) :=
    (structureSheafModule X).val
  let : Module (S.presheaf.stalk (f.toLRSHom.toShHom.hom.base x)) (X.presheaf.stalk x) :=
    Module.compHom _ (f.toLRSHom.toShHom.hom.stalkMap x).hom
  let : Module (S.presheaf.stalk (f.toLRSHom.toShHom.hom.base x))
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) :=
    Module.compHom _ (f.toLRSHom.toShHom.hom.stalkMap x).hom
  have : Module.Flat (S.presheaf.stalk (f.toLRSHom.toShHom.hom.base x))
      (X.presheaf.stalk x) := Flat.stalkMap f x
  let e : (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x)
      ≃ₗ[X.presheaf.stalk x] (X.presheaf.stalk x) := structureSheafStalkLinearEquiv X x
  let e' : (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x)
      ≃ₗ[S.presheaf.stalk (f.toLRSHom.toShHom.hom.base x)] (X.presheaf.stalk x) :=
    { e.toAddEquiv with
      map_smul' := fun r m ↦ e.map_smul ((f.toLRSHom.toShHom.hom.stalkMap x).hom r) m }
  exact Module.Flat.of_linearEquiv e'

end AlgebraicGeometry
