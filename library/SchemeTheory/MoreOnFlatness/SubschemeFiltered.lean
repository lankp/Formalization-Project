/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/SubschemeFiltered.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation

/-!
# Closed subschemes of finite presentation containing a closed subscheme

Let $Z$ be a closed subscheme of a scheme $X$. The closed subschemes of $X$ that contain $Z$ and are
of finite presentation over $X$ form a directed inverse system.

## Main definitions

* `DCAG.Flatness.FinitePresentationSubscheme`: the ideal sheaves of these closed subschemes
* `DCAG.Flatness.subschemeDiagram`: their inverse system over $X$

## Main results

* `DCAG.Flatness.finitePresentationSubscheme_isFiltered`: the system is directed

## References

* [Stacks Project, Tag 0EV9](https://stacks.math.columbia.edu/tag/0EV9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Flatness

/-- The ideal sheaves contained in `K` whose closed subschemes are of finite presentation over `X`.
-/
abbrev FinitePresentationSubscheme {X : Scheme.{u}} (K : X.IdealSheafData) :=
  {J : X.IdealSheafData // FinitePresentation J.subschemeι ∧ J ≤ K}

/-- The inverse system over `X` of the closed subschemes of finite presentation that contain the
closed subscheme of `K`. -/
def subschemeDiagram {X : Scheme.{u}} (K : X.IdealSheafData) :
    (FinitePresentationSubscheme K)ᵒᵖ ⥤ Over X where
  obj J := Over.mk J.unop.val.subschemeι
  map {J H} f := Over.homMk (Scheme.IdealSheafData.inclusion f.unop.le) (by simp)
  map_id J := by ext; simp
  map_comp f g := by ext; simp

/-- The closed subschemes of finite presentation that contain a closed subscheme form a directed
system. -/
theorem finitePresentationSubscheme_isFiltered {X : Scheme.{u}} (K : X.IdealSheafData) :
    IsFiltered (FinitePresentationSubscheme K) := by
  have : Nonempty (FinitePresentationSubscheme K) :=
    ⟨⟨⊥, finitePresentation_subschemeι_bot, bot_le⟩⟩
  have : IsDirectedOrder (FinitePresentationSubscheme K) :=
    ⟨fun J H ↦ ⟨⟨J.1 ⊔ H.1, finitePresentation_subschemeι_sup J.2.1 H.2.1,
      sup_le J.2.2 H.2.2⟩, Subtype.coe_le_coe.mp le_sup_left,
      Subtype.coe_le_coe.mp le_sup_right⟩⟩
  infer_instance

end DCAG.Flatness

end
