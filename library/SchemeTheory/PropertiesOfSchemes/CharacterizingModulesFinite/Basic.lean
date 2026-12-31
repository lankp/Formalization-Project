/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/CharacterizingModulesFinite/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Schemes.QuasiCoherent.FiniteTypeIdealSheaf

/-!
# Ideal sheaves of finite type on affine schemes

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isFiniteType_of_fg_ideal_top`: on an affine scheme an
  ideal sheaf with finitely generated global ideal is of finite type.

## References

* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- On an affine scheme an ideal sheaf whose global ideal is finitely generated is of finite
type. -/
theorem Scheme.IdealSheafData.isFiniteType_of_fg_ideal_top {Z : Scheme.{u}} [IsAffine Z]
    (I : Z.IdealSheafData) (h : (I.ideal ⟨⊤, isAffineOpen_top Z⟩).FG) : I.IsFiniteType := by
  refine Scheme.IdealSheafData.isFiniteType_of_forall_exists_basicOpen I fun U x hx ↦ ?_
  obtain ⟨f, g, hfg, hxf⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter U.2 (isAffineOpen_top Z) x ⟨hx, trivial⟩
  refine ⟨f, hxf, ?_⟩
  have heq : Z.affineBasicOpen f =
      Z.affineBasicOpen (U := ⟨⊤, isAffineOpen_top Z⟩) g := Subtype.ext hfg
  rw [heq, ← I.map_ideal_basicOpen ⟨⊤, isAffineOpen_top Z⟩ g]
  exact h.map _

end AlgebraicGeometry
