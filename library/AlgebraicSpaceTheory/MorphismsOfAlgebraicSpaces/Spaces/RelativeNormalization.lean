/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeNormalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat

/-!
# The identity is surjective and étale

## Main results

* `AlgebraicGeometry.Space.isSurjective_id`: the identity is surjective.
* `AlgebraicGeometry.Space.isEtale_id`: the identity is étale.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The identity of a presheaf is surjective on points. -/
theorem isSurjective_id (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsSurjective B S hS (𝟙 X) :=
  fun x ↦ ⟨x, congrFun (pointsMap_id B S hS X) x⟩

/-- The identity of a presheaf is étale. -/
theorem isEtale_id (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsEtale B S hS (𝟙 X) := fun _ _ hφ ↦ by simpa using hφ

end AlgebraicGeometry.Space

end
