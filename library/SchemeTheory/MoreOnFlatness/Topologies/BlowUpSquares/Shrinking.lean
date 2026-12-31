/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BlowUpSquares/Shrinking.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.IsomorphismAwayFromCenter
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic

/-!
# Ideal sheaves with zero inverse image

## Main results

* `AlgebraicGeometry.le_ker_iff_comap_eq_bot`: an ideal sheaf is contained in the kernel of a
  morphism if and only if its inverse image is zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An ideal sheaf is contained in the kernel of a morphism if and only if its inverse image is
zero. -/
theorem le_ker_iff_comap_eq_bot {X Y : Scheme.{u}} (J : X.IdealSheafData) (f : Y ⟶ X) :
    J ≤ f.ker ↔ J.comap f = ⊥ := by
  rw [← Scheme.IdealSheafData.map_bot f, Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff]

end AlgebraicGeometry
