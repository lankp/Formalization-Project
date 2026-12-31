/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlgebraSheafFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage
public import Mathlib.RingTheory.Etale.Finite

/-!
# The structure sheaf as an algebra of finite type

## Main definitions

* `AlgebraicGeometry.Space.unitAlgebraHom`: the morphism of algebra sheaves `𝒪_Y ⟶ A`.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.IsFiniteType.of_surjective_app`: finite type passes to the
  target of a morphism that is surjective on sections over the affine étale charts.
* `AlgebraicGeometry.Space.isFiniteType_unitAlgebra`: `𝒪_Y` is of finite type over itself.

## References

* [Stacks Project, Tag 082B](https://stacks.math.columbia.edu/tag/082B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F)

namespace AlgebraSheaf

variable {B S hS F hF}

/-- Finite type passes to the target of a morphism that is surjective on sections over the affine
étale charts. -/
theorem IsFiniteType.of_surjective_app {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (hf : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        Function.Surjective (f.right.hom.app (.op U)).hom)
    (hA : A.IsFiniteType) : C.IsFiniteType := by
  intro U hU
  rw [← comp_algebraMap f (.op U)]
  exact (hA U hU).comp_surjective (hf U hU)

end AlgebraSheaf

/-! ### The structure sheaf as an algebra over itself -/

/-- The morphism of algebra sheaves `𝒪_Y ⟶ A` given by the structure map of `A`. -/
def unitAlgebraHom (Y : AlgebraicSpaces B S hS) (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) :
    unitAlgebra B S hS Y ⟶ A :=
  ⟨A.hom, fun _ _ ↦ rfl⟩

/-- The morphism of sheaves of rings of `unitAlgebraHom` is the structure map of `A`. -/
@[simp]
theorem unitAlgebraHom_right (Y : AlgebraicSpaces B S hS)
    (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) :
    (unitAlgebraHom B S hS Y A).right = A.hom :=
  rfl

/-- The structure sheaf is of finite type as an algebra over itself. -/
theorem isFiniteType_unitAlgebra (Y : AlgebraicSpaces B S hS) :
    (unitAlgebra B S hS Y).IsFiniteType :=
  fun _ _ ↦ RingHom.FiniteType.id _

end AlgebraicGeometry.Space
