/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/MappingConeTriangleDegreewiseIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The connecting morphism of a mapping cone in a degree where the target vanishes

## Main results

* `CochainComplex.mappingCone.isIso_triangle_mor₃_f`: for `φ : F ⟶ G` with `G^p = 0` the morphism
  `cone(φ) ⟶ F⟦1⟧` is an isomorphism in degree `p`.

## References

* [SGA 4, Exposé XVII, 1.1.1]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace CochainComplex.mappingCone

variable {C : Type u} [Category.{v} C] [Preadditive C] {F G : CochainComplex C ℤ} (φ : F ⟶ G)
  [HasHomotopyCofiber φ]

/-- If `G^p = 0`, then the connecting morphism `cone(φ) ⟶ F⟦1⟧` of `φ : F ⟶ G` is an isomorphism in
degree `p`. -/
@[sga "4 XVII 1.1.1" "Clause"]
theorem isIso_triangle_mor₃_f [HasBinaryBiproducts C] (p : ℤ) (hp : IsZero (G.X p)) :
    IsIso ((triangle φ).mor₃.f p) := by
  obtain ⟨u, hu⟩ : ∃ u : F.X (p + 1) ⟶ (mappingCone φ).X p,
      u = (inl φ).v (p + 1) p (by lia) := ⟨_, rfl⟩
  have h₁ : IsIso u := by rw [hu]; exact isIso_inl_v φ (p + 1) p (by lia) hp
  have hneg : IsIso (-(F.shiftFunctorObjXIso 1 p (p + 1) (by lia)).inv) := by
    refine ⟨-(F.shiftFunctorObjXIso 1 p (p + 1) (by lia)).hom, ?_, ?_⟩
    · rw [Preadditive.neg_comp_neg]
      exact (F.shiftFunctorObjXIso 1 p (p + 1) (by lia)).inv_hom_id
    · rw [Preadditive.neg_comp_neg]
      exact (F.shiftFunctorObjXIso 1 p (p + 1) (by lia)).hom_inv_id
  have h₂ : IsIso (u ≫ (triangle φ).mor₃.f p) := by
    rw [hu, inl_v_triangle_mor₃_f φ (p + 1) p (by lia)]
    exact hneg
  exact IsIso.of_isIso_comp_left u _

end CochainComplex.mappingCone

end
