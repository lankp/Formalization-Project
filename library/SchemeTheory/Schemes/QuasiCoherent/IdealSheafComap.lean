/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/IdealSheafComap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# An ideal sheaf is determined on an affine open cover

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.eq_of_comap_eq_of_iUnion_range_eq_univ`: two ideal
  sheaves with the same pullback to every member of a cover by affine open subschemes are equal.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- Let the images of open immersions `g i : Z i ⟶ X` from affine schemes cover `X`.  Two ideal
sheaves on `X` with the same pullback along every `g i` are equal. -/
theorem eq_of_comap_eq_of_iUnion_range_eq_univ {ι : Type*} {Z : ι → Scheme.{u}}
    [∀ i, IsAffine (Z i)] (g : ∀ i, Z i ⟶ X) [∀ i, IsOpenImmersion (g i)]
    (hg : ⋃ i, Set.range (g i).base = Set.univ) {I J : X.IdealSheafData}
    (h : ∀ i, I.comap (g i) = J.comap (g i)) : I = J := by
  refine ext_of_iSup_eq_top
    (fun i ↦ ⟨g i ''ᵁ ⊤, (isAffineOpen_top (X := Z i)).image_of_isOpenImmersion (g i)⟩)
    (SetLike.coe_injective ?_) fun i ↦ ?_
  · simpa [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.coe_opensRange] using hg
  · have hi := congrArg (fun K : (Z i).IdealSheafData ↦ K.ideal ⟨⊤, isAffineOpen_top _⟩) (h i)
    rw [ideal_comap_of_isOpenImmersion, ideal_comap_of_isOpenImmersion] at hi
    exact Ideal.comap_injective_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((g i).appIso ⊤).inv).2 hi

end AlgebraicGeometry.Scheme.IdealSheafData
