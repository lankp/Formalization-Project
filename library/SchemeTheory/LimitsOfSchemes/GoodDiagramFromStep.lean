/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/GoodDiagramFromStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.FiniteTypeModel
public import SchemeTheory.LimitsOfSchemes.FiniteTypeClosedInFinitePresentation.Glueing
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic

/-!
# Existence of good diagrams

A quasi-separated morphism of finite type to a limit of Noetherian schemes with affine transition
morphisms has a good diagram.

## Main results

* `AlgebraicGeometry.LimitNoetherianSituation.nonempty_goodDiagram`: the statement above.
* `AlgebraicGeometry.LimitNoetherianSituation.nonempty_goodDiagram_id`: a good diagram for the
  identity of the limit.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.LimitNoetherianSituation

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-- A scheme of finite presentation over the limit of a limit-Noetherian situation is the base
change of one of finite presentation over a stage. -/
@[sga "3 VIB 10.0" "(ii), special case", sga "4 VII 5.2" "b: noetherian stages"]
theorem exists_finitePresentationModel_pullbackIso (D : LimitNoetherianSituation.{u, u} I)
    (X' : Scheme.{u}) (p : X' ⟶ D.limitScheme) (hp : FinitePresentation p) :
    ∃ (j : I) (W : Scheme.{u}) (w : W ⟶ D.system.obj (op j)) (_ : FinitePresentation w)
      (e : X' ≅ pullback (D.limitCone.π.app (op j)) w),
      e.hom ≫ pullback.fst (D.limitCone.π.app (op j)) w = p := by
  have haff : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.system.map a) := fun a ↦
    D.transition_affine a
  have hcs : ∀ i : Iᵒᵖ, CompactSpace (D.system.obj i) := fun i ↦
    have := D.noetherian i.unop; inferInstance
  have hqs : ∀ i : Iᵒᵖ, QuasiSeparatedSpace (D.system.obj i) := fun i ↦
    have := D.noetherian i.unop; inferInstance
  obtain ⟨i, Xi, hXi, ⟨e⟩⟩ :=
    LimitFPObjectDescent.exists_model_of_finitePresentation D.system D.limitCone D.isLimit
      (Over.mk p) hp
  refine ⟨i.unop, Xi.left, Xi.hom, hXi,
    (Over.forget _).mapIso e ≪≫ pullbackSymmetry Xi.hom (D.limitCone.π.app i), ?_⟩
  change ((Over.forget _).mapIso e).hom ≫
      (pullbackSymmetry Xi.hom (D.limitCone.π.app i)).hom ≫
      pullback.fst (D.limitCone.π.app i) Xi.hom = p
  rw [pullbackSymmetry_hom_comp_fst]
  exact Over.w e.hom

/-- A quasi-separated morphism of finite type to the limit of a limit-Noetherian situation has a
good diagram. -/
theorem nonempty_goodDiagram
    (D : LimitNoetherianSituation.{u, u} I) {X : Scheme.{u}} (f : X ⟶ D.limitScheme)
    [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f] :
    Nonempty (GoodDiagram D f) := by
  have : CompactSpace X := D.compactSpace_of_quasiCompact_toLimitScheme f
  have : QuasiSeparatedSpace X := D.quasiSeparatedSpace_of_quasiSeparated_toLimitScheme f
  have : QuasiSeparatedSpace D.limitScheme := D.quasiSeparatedSpace_limitScheme
  obtain ⟨X', p, ι, hp, hι, hιp⟩ := exists_finitePresentation_isClosedImmersion f
  obtain ⟨j, W, w, hw, e, he⟩ := D.exists_finitePresentationModel_pullbackIso X' p hp
  have := hw.locallyOfFinitePresentation
  exact nonempty_goodDiagram_of_isClosedImmersion D j w inferInstance hw.quasiCompact (ι ≫ e.hom)
    inferInstance (by rw [Category.assoc, he, hιp])

/-- The identity of the limit of a limit-Noetherian situation has a good diagram. -/
theorem nonempty_goodDiagram_id (D : LimitNoetherianSituation.{u, u} I) :
    Nonempty (GoodDiagram D (𝟙 D.limitScheme)) := by
  obtain ⟨j⟩ : Nonempty I := inferInstance
  refine nonempty_goodDiagram_of_isClosedImmersion D j (𝟙 (D.system.obj (op j)))
    inferInstance inferInstance
    (inv (pullback.fst (D.limitCone.π.app (op j)) (𝟙 (D.system.obj (op j))))) ?_ ?_
  · infer_instance
  · exact IsIso.inv_hom_id _

end AlgebraicGeometry.LimitNoetherianSituation
