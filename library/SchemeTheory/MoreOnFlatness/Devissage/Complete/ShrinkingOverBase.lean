/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/ShrinkingOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.MoreOnFlatness.Devissage.Complete

/-!
# The base of a complete dévissage

The base of a nonempty complete dévissage is affine.

## Main results

* `AlgebraicGeometry.isAffine_of_devissageChain`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The base of a nonempty complete dévissage is affine. -/
lemma isAffine_of_devissageChain {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType}
    (C : DevissageChain s X f F hl hq ht) : IsAffine S := by
  cases C with
  | last stage _ => exact stage.oneStep.affine_S
  | more stage _ _ _ _ => exact stage.oneStep.affine_S

end AlgebraicGeometry

end
