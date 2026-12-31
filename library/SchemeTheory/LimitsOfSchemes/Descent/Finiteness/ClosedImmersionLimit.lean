/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Finiteness/ClosedImmersionLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import SchemeTheory.LimitsOfSchemes.IdealSheafFiniteType.Basic

/-!
# A closed immersion as a limit of closed immersions of finite presentation

A closed subscheme of a quasi-compact and quasi-separated scheme `Y` is the limit of the closed
subschemes of `Y` of finite presentation that contain it.

## References

* [Stacks Project, Tag 09ZP](https://stacks.math.columbia.edu/tag/09ZP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Flatness

universe u

namespace AlgebraicGeometry

/-- A closed immersion into a quasi-compact and quasi-separated scheme `Y` is a directed inverse
limit, over `Y`, of closed immersions of finite presentation into `Y`. -/
@[stacks 09ZP]
theorem exists_isLimit_closedImmersion_finitePresentation {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] [CompactSpace Y] [QuasiSeparatedSpace Y] :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (D : Functor Iᵒᵖ Scheme.{u}) (t : D ⟶ (Functor.const Iᵒᵖ).obj Y)
      (p : (Functor.const Iᵒᵖ).obj X ⟶ D) (_ : IsLimit (Cone.mk X p)),
      p ≫ t = (Functor.const Iᵒᵖ).map f ∧
        ∀ i, IsClosedImmersion (t.app i) ∧ FinitePresentation (t.app i) := by
  have := finitePresentationSubscheme_isFiltered f.ker
  have := isCofiltered_finitePresentationSubscheme_op f.ker
  have : IsConnected (FinitePresentationSubscheme f.ker)ᵒᵖ := IsCofiltered.isConnected _
  refine ⟨FinitePresentationSubscheme f.ker, inferInstance, IsFiltered.nonempty,
    IsFiltered.isDirectedOrder _, subschemeDiagram f.ker ⋙ Over.forget Y,
    { app J := ((subschemeDiagram f.ker).obj J).hom },
    ((Over.forget Y).mapCone (finitePresentationCone f le_rfl)).π,
    isLimitOfPreserves (Over.forget Y) (isLimitFinitePresentationConeOfQcqs f), ?_,
    fun J ↦ ⟨isClosedImmersion_subschemeDiagram_obj _ J, J.unop.2.1⟩⟩
  ext J
  exact Over.w ((finitePresentationCone f le_rfl).π.app J)

end AlgebraicGeometry
