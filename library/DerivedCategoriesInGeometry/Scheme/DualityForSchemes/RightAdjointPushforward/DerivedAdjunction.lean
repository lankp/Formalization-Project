/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.AlgebraicGeometry.Modules.Presheaf

/-!
# The sheaf of rings `f₊ 𝒪_Y` and restriction of scalars

For a morphism `f : Y ⟶ X` of schemes, the direct image `f₊ 𝒪_Y` is a sheaf of rings on `X`.
Restriction of scalars along a morphism of sheaves of rings preserves finite limits.

## Main definitions

* `AlgebraicGeometry.pushforwardRingCatSheaf`: the sheaf of rings `f₊ 𝒪_Y` on `X`.

## Main results

* `AlgebraicGeometry.restrictionPreservesFiniteLimits`: restriction of scalars preserves finite
  limits.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Restriction of scalars between sheaves of modules preserves finite limits. -/
noncomputable instance restrictionPreservesFiniteLimits {C : Type*}
    [Category C] {J : GrothendieckTopology C} {R R' : Sheaf J RingCat} (α : R ⟶ R') :
    Limits.PreservesFiniteLimits (SheafOfModules.restrictScalars α) := by
  have h : Limits.PreservesFiniteLimits
      (SheafOfModules.restrictScalars α ⋙ SheafOfModules.toSheaf R) := by
    change Limits.PreservesFiniteLimits (SheafOfModules.toSheaf R')
    infer_instance
  exact Limits.preservesFiniteLimits_of_reflects_of_preserves
    (SheafOfModules.restrictScalars α) (SheafOfModules.toSheaf R)

/-- The direct image `f₊ 𝒪_Y` of the structure sheaf, as a sheaf of rings on the target of `f`. -/
noncomputable abbrev pushforwardRingCatSheaf {X Y : Scheme.{u}} (f : Y ⟶ X) :=
  ((TopologicalSpace.Opens.map f.base).sheafPushforwardContinuous
      RingCat (Opens.grothendieckTopology X)
        (Opens.grothendieckTopology Y)).obj Y.ringCatSheaf

end AlgebraicGeometry
