/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeLimitFinitePresentation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.FiniteTypeClosedInFinitePresentation.Glueing
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit.Basic
public import SchemeTheory.LimitsOfSchemes.SeparatedStage

/-!
# Separated morphisms of finite type and finite presentation

A separated morphism of finite type onto a quasi-compact quasi-separated scheme factors as a closed
immersion followed by a separated morphism of finite presentation.

## Main definitions

* `AlgebraicGeometry.properStageSituation`: the closed enlargements of finite presentation as an
  `AlgebraicGeometry.DescentSituation`.

## Main results

* `AlgebraicGeometry.exists_isClosedImmersion_into_isSeparated_finitePresentation`: the
  factorization.

## References

* [Stacks Project, Tag 01ZJ](https://stacks.math.columbia.edu/tag/01ZJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Flatness

universe u

namespace AlgebraicGeometry

/-- The finite-presentation closed enlargements of a closed subscheme are a directed set. -/
instance isDirected_finitePresentationSubscheme {Y : Scheme.{u}} (K : Y.IdealSheafData) :
    IsDirected (FinitePresentationSubscheme K) (· ≤ ·) :=
  ⟨fun J H ↦ ⟨⟨J.1 ⊔ H.1, finitePresentation_subschemeι_sup J.2.1 H.2.1, sup_le J.2.2 H.2.2⟩,
    Subtype.coe_le_coe.mp le_sup_left, Subtype.coe_le_coe.mp le_sup_right⟩⟩

variable {X Y S : Scheme.{u}}

/-- For a closed immersion `j : X ⟶ Y` with `Y` quasi-compact and quasi-separated, the inverse
system of the finite-presentation closed subschemes of `Y` containing `X`, with its limit cone at
`X` and base point `Y`. -/
def properStageSituation (j : X ⟶ Y) [IsClosedImmersion j] [CompactSpace Y]
    [QuasiSeparatedSpace Y] : DescentSituation.{u, u} (FinitePresentationSubscheme j.ker) where
  system := properStageDiagram j
  transition_affine {_ _} g :=
    have := isClosedImmersion_subschemeDiagram_map j.ker g
    inferInstanceAs (IsAffineHom ((subschemeDiagram j.ker).map g).left)
  quasiCompact i :=
    QuasiCompact.compactSpace_of_compactSpace ((subschemeDiagram j.ker).obj (op i)).hom
  quasiSeparated i :=
    quasiSeparatedSpace_of_quasiSeparated ((subschemeDiagram j.ker).obj (op i)).hom
  limitCone := Cone.mk X (properStageCone j)
  isLimit := isLimitProperStageCone j
  base := ⟨⊥, finitePresentation_subschemeι_bot, bot_le⟩

/-- Each leg of the cone of `AlgebraicGeometry.properStageSituation`, followed by the structure
morphism of its stage over `S`, is the composite `j ≫ p`. -/
theorem properStageCone_app_comp_properStageStructure_app (j : X ⟶ Y) [IsClosedImmersion j]
    (p : Y ⟶ S) (i : (FinitePresentationSubscheme j.ker)ᵒᵖ) :
    (properStageCone j).app i ≫ (properStageStructure j p).app i = j ≫ p := by
  simpa using NatTrans.congr_app (properStageCone_comp_properStageStructure j p) i

/-- A separated morphism of finite type onto a quasi-compact quasi-separated scheme factors as a
closed immersion followed by a separated morphism of finite presentation. -/
@[stacks 01ZJ]
theorem exists_isClosedImmersion_into_isSeparated_finitePresentation
    (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    [CompactSpace S] [QuasiSeparatedSpace S] :
    ∃ (X' : Scheme.{u}) (f' : X' ⟶ S) (i : X ⟶ X'),
      IsSeparated f' ∧ FinitePresentation f' ∧ IsClosedImmersion i ∧ i ≫ f' = f := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨Y, p, ι, hp, hι, hfac, hYc, hYq⟩ :=
    exists_qcqs_finitePresentation_isClosedImmersion f
  have := hι
  have := hYc
  have := hYq
  have hsep : IsSeparated ((properStageCone ι).app (op (properStageSituation ι).base) ≫
      (properStageStructure ι p).app (op (properStageSituation ι).base)) := by
    rw [properStageCone_app_comp_properStageStructure_app ι p, hfac]
    infer_instance
  obtain ⟨i₀, hi₀⟩ :=
    eventually_isSeparated_app (properStageSituation ι) (properStageStructure ι p) hsep
  refine ⟨(properStageDiagram ι).obj (op i₀), (properStageStructure ι p).app (op i₀),
    (properStageCone ι).app (op i₀),
    hi₀ i₀ le_rfl, finitePresentation_properStageStructure_app ι p hp _,
    isClosedImmersion_properStageCone_app ι _, ?_⟩
  rw [properStageCone_app_comp_properStageStructure_app ι p, hfac]

end AlgebraicGeometry
