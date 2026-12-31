/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/Artinian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Artinian
public import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms from spectra of Artinian rings

* `AlgebraicGeometry.isAffineHom_of_isArtinianRing`: every morphism from the spectrum of an Artinian
  ring to a scheme is affine.

## References

* [Stacks Project, Tag 01SI](https://stacks.math.columbia.edu/tag/01SI)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks 01SI.** Every morphism from the spectrum of an Artinian ring to a scheme is affine. -/
@[stacks 01SI]
lemma isAffineHom_of_isArtinianRing {A : CommRingCat.{u}} [IsArtinianRing A]
    {S : Scheme.{u}} (f : Spec A ⟶ S) : IsAffineHom f := by
  refine ⟨fun U _ ↦ ?_⟩
  have : Finite (f ⁻¹ᵁ U) := .of_injective Subtype.val Subtype.val_injective
  exact (inferInstance : IsAffine (f ⁻¹ᵁ U))

end AlgebraicGeometry
