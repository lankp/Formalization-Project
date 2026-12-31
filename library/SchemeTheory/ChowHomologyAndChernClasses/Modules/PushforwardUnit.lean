/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Degrees/DimensionLayerStructureSheafClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The structure sheaf and direct images along an isomorphism

## Main results

* `DCAG.Chow.isIso_unitToPushforwardObjUnit_of_isIso`: the comparison map from the structure sheaf
  of the target to the direct image of the structure sheaf of the source is an isomorphism for an
  isomorphism of schemes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

variable {X : Scheme.{u}}

/-- The comparison map from the structure sheaf of the target to the direct image of the structure
sheaf of the source is an isomorphism for an isomorphism of schemes. -/
theorem isIso_unitToPushforwardObjUnit_of_isIso {Z W : Scheme.{u}} (e : Z ⟶ W) [IsIso e] :
    IsIso (_root_.SheafOfModules.unitToPushforwardObjUnit e.toRingCatSheafHom) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  change IsIso (((forget₂ CommRingCat RingCat) ⋙ forget₂ RingCat Ab).map (e.app U))
  infer_instance

end DCAG.Chow
