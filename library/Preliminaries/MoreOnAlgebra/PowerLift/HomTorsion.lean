/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/PowerLift/HomTorsion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Power-torsion groups of morphisms in a linear triangulated category

Let `C` be an `R`-linear pretriangulated category and `g ∈ R`. The group `Hom(X, E)` is `g`-power
torsion if every morphism `X ⟶ E` is killed by a power of `g`.

## Main definitions

* `DCAG.Koszul.PowerLift.HomPowerTorsion`: this property.

## Main results

* `DCAG.Koszul.PowerLift.HomPowerTorsion.of_distTriang₂`, `…of_distTriang₃`: it passes to the third
  object of a distinguished triangle from the other two.

## References

* [Stacks Project, Tag 08E3](https://stacks.math.columbia.edu/tag/08E3)
* [Stacks Project, Tag 062C](https://stacks.math.columbia.edu/tag/062C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.Koszul.PowerLift

universe v u

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- Every morphism `X ⟶ E` is killed by a power of `g`. -/
def HomPowerTorsion (g : R) (X E : C) : Prop :=
  ∀ φ : X ⟶ E, ∃ k : ℕ, g ^ k • φ = 0

namespace HomPowerTorsion

variable {g : R} {X E : C}

/-- If `X` is zero, then `Hom(X, E)` is `g`-power torsion. -/
theorem of_isZero (hX : IsZero X) (E : C) : HomPowerTorsion g X E :=
  fun _ ↦ ⟨0, hX.eq_of_src _ _⟩

/-- The property depends only on the isomorphism class of `X`. -/
theorem of_iso {X' : C} (e : X ≅ X') (h : HomPowerTorsion g X E) :
    HomPowerTorsion g X' E := by
  intro φ
  obtain ⟨k, hk⟩ := h (e.hom ≫ φ)
  refine ⟨k, ?_⟩
  rw [← Category.id_comp (g ^ k • φ), ← e.inv_hom_id, Category.assoc, Linear.comp_smul, hk,
    comp_zero]

section Triangulated

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Let `X ⟶ Y ⟶ Z` be part of a distinguished triangle such that `Hom(X, E)` is `g`-power torsion.
For every `t : Y ⟶ E` a multiple `g ^ k t` factors through `Z`. -/
private theorem exists_factor_aux (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : HomPowerTorsion g T.obj₁ E) (t : T.obj₂ ⟶ E) :
    ∃ (k : ℕ) (u : T.obj₃ ⟶ E), g ^ k • t = T.mor₂ ≫ u := by
  obtain ⟨k, hk⟩ := h₁ (T.mor₁ ≫ t)
  obtain ⟨u, hu⟩ := T.yoneda_exact₂ hT (g ^ k • t) (by rw [Linear.comp_smul, hk])
  exact ⟨k, u, hu⟩

/-- Let `X ⟶ Y ⟶ Z` be part of a distinguished triangle. If `Hom(X, E)` and `Hom(Z, E)` are
`g`-power torsion, then so is `Hom(Y, E)`. -/
theorem of_distTriang₂ (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : HomPowerTorsion g T.obj₁ E) (h₃ : HomPowerTorsion g T.obj₃ E) :
    HomPowerTorsion g T.obj₂ E := by
  intro φ
  obtain ⟨m, ψ, hψ⟩ := exists_factor_aux T hT h₁ φ
  obtain ⟨n, hn⟩ := h₃ ψ
  refine ⟨n + m, ?_⟩
  rw [pow_add, mul_smul, hψ, ← Linear.comp_smul, hn, comp_zero]

/-- Let `X ⟶ Y ⟶ Z` be part of a distinguished triangle. If `Hom(Y, E)` and `Hom(X⟦1⟧, E)` are
`g`-power torsion, then so is `Hom(Z, E)`. -/
theorem of_distTriang₃ (T : Triangle C) (hT : T ∈ distTriang C)
    (h₂ : HomPowerTorsion g T.obj₂ E) (h₁ : HomPowerTorsion g (T.obj₁⟦(1 : ℤ)⟧) E) :
    HomPowerTorsion g T.obj₃ E :=
  of_distTriang₂ T.rotate (rot_of_distTriang T hT) h₂ h₁

end Triangulated

end HomPowerTorsion

end DCAG.Koszul.PowerLift
