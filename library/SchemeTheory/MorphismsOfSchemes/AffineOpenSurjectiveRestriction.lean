/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/AffineOpenSurjectiveRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic

/-!
# Affine opens of the base contained in the image of an open

* `DCAG.Morphisms.exists_affineOpen_le_surjective_on_restriction`: for an open map `f : X ⟶ S` of
  schemes, a point `x` of an open `V` of `X` and an open neighbourhood `A` of `f x`, there is an
  affine open `W ≤ A` containing `f x` onto which `V ∩ f⁻¹(W)` surjects. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Morphisms

/-- For `f` an open map, a point `x` of an open `V` of the source and an open
neighbourhood `A` of `f x`, there is an affine open `W ≤ A` of the base containing `f x` such
that `V ∩ f ⁻¹ᵁ W` surjects onto `W`. -/
theorem exists_affineOpen_le_surjective_on_restriction
    {X S : Scheme.{u}} (f : X ⟶ S) (hf : IsOpenMap f)
    (V : X.Opens) (x : X) (hx : x ∈ V) (A : S.Opens) (hA : f x ∈ A) :
    ∃ W : S.Opens, f x ∈ W ∧ W ≤ A ∧ IsAffineOpen W ∧
      Function.Surjective ((((f ⁻¹ᵁ W).ι ⁻¹ᵁ V).ι) ≫ (f ∣_ W)).base := by
  obtain ⟨_, ⟨W : S.Opens, hW, rfl⟩, hxW, hWA⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open
      (show f x ∈ f '' (V : Set X) ∩ (A : Set S) from ⟨⟨x, hx, rfl⟩, hA⟩)
      ((hf _ V.isOpen).inter A.isOpen)
  refine ⟨W, hxW, fun s hs ↦ (hWA hs).2, hW, fun s ↦ ?_⟩
  obtain ⟨y, hy, hys⟩ := (hWA s.property).1
  have hyW : y ∈ f ⁻¹ᵁ W := by
    change f y ∈ W
    rw [hys]
    exact s.property
  refine ⟨⟨⟨y, hyW⟩, hy⟩, Subtype.ext ?_⟩
  change (f ∣_ W ≫ W.ι) ⟨y, hyW⟩ = s.val
  rwa [morphismRestrict_ι]

end DCAG.Morphisms

end
