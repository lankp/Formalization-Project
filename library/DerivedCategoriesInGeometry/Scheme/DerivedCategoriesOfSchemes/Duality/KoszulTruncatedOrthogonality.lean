/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulTruncatedOrthogonality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Shift.Basic

/-!
# Morphisms and shifts

## Main results

* `DCAG.DerivedTruncation.subsingleton_hom_shift_one_of_subsingleton_hom`: if
  `Hom(K⟦m - 1⟧, E) = 0`, then `Hom(K⟦m⟧, E⟦1⟧) = 0`.

## References

* [Stacks Project, Tag 0GEK](https://stacks.math.columbia.edu/tag/0GEK)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.DerivedTruncation

universe w₁ w₂ v₁ v₂ u₁ u₂

/-! ### Shifting a Hom-group -/

/-- If `Hom(K⟦m'⟧, E) = 0` and `m' + 1 = m`, then `Hom(K⟦m⟧, E⟦1⟧) = 0`. -/
theorem subsingleton_hom_shift_one_of_subsingleton_hom {A : Type u₁} [Category.{v₁} A]
    [HasShift A ℤ] {K E : A} (m m' : ℤ) (hm : m' + 1 = m)
    (h : Subsingleton (K⟦m'⟧ ⟶ E)) : Subsingleton (K⟦m⟧ ⟶ E⟦(1 : ℤ)⟧) := by
  have hα := (shiftFunctorAdd' A m (-1) m' (by lia)).app K
  have hβ := (shiftFunctorCompIsoId A (1 : ℤ) (-1) (by lia)).app E
  exact ⟨fun u v ↦ (shiftFunctor A (-1 : ℤ)).map_injective <| (cancel_mono hβ.hom).mp
    ((cancel_epi hα.hom).mp (h.allEq (hα.hom ≫ (shiftFunctor A (-1 : ℤ)).map u ≫ hβ.hom)
      (hα.hom ≫ (shiftFunctor A (-1 : ℤ)).map v ≫ hβ.hom)))⟩

end DCAG.DerivedTruncation

end
