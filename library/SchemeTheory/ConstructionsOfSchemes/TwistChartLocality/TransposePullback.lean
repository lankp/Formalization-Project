/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/TransposePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The image of a transpose under a further left adjoint

Let `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` be adjunctions with composite `L₁ ⋙ L₂ ⊣ R₂ ⋙ R₁`, and let
`θ : L₁.obj X ⟶ Y` be the transpose of `g : X ⟶ R₁.obj Y`. Then `L₂.map θ` is the transpose, for the
composite, of `g` followed by `R₁` applied to the unit of `adj₂`.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.map_homEquiv_symm`: For `g : X ⟶ R₁.obj Y`, the image
  under `L₂` of the transpose of `g` along `adj₁` is the transpose, along the composite adjunction,
  of `g` followed by `R₁` applied to the unit of `adj₂`.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.AlgebraicGeometry.TwistChartLocality

/-! ### The abstract identification -/

section Abstract

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- For `g : X ⟶ R₁.obj Y`, the image under `L₂` of the transpose of `g` along `adj₁` is the
transpose, along the composite adjunction, of `g` followed by `R₁` applied to the unit of `adj₂`. -/
theorem map_homEquiv_symm {X : C} {Y : D} (g : X ⟶ R₁.obj Y) :
    L₂.map ((adj₁.homEquiv X Y).symm g) =
      ((adj₁.comp adj₂).homEquiv X (L₂.obj Y)).symm
        (g ≫ R₁.map (adj₂.unit.app Y)) := by
  rw [Equiv.eq_symm_apply, Adjunction.comp_homEquiv]
  simp [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]

end Abstract

end DCAG.AlgebraicGeometry.TwistChartLocality
