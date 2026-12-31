/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/SyntomicFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.LocalCompleteIntersection
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Dimension

/-!
# Syntomic morphisms are Cohen–Macaulay

## Main results

* `AlgebraicGeometry.isCohenMacaulay_of_syntomic_over_field`: a scheme syntomic over a field is
  Cohen–Macaulay.
* `AlgebraicGeometry.isCohenMacaulay_fiber_of_syntomic`: the fibres of a syntomic morphism are
  Cohen–Macaulay.
* `AlgebraicGeometry.isCohenMacaulay_of_syntomic`: a syntomic morphism is Cohen–Macaulay.

## References

* [Stacks Project, Tag 01UG](https://stacks.math.columbia.edu/tag/01UG)
* [Stacks Project, Tag 00SB](https://stacks.math.columbia.edu/tag/00SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A scheme syntomic over a field is Cohen–Macaulay. -/
public theorem isCohenMacaulay_of_syntomic_over_field {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (hf : Syntomic f) : IsCohenMacaulay X := by
  have _ : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf
  have _ : LocallyOfFiniteType f := inferInstance
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine ((isCohenMacaulay_tfae_stalk X).out 2 1 rfl rfl).mp ⟨inferInstance, fun x ↦ ?_⟩
  have hci := ((localCompleteIntersection_tfae k X f).out 1 3 rfl rfl).mp hf x
  refine ⟨inferInstance, ?_⟩
  let _ : Algebra k (X.presheaf.stalk x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
  exact (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay (X.presheaf.stalk x)).mpr
    (IsCompleteIntersection.isMaximalCohenMacaulay hci)

/-- The fibres of a syntomic morphism are Cohen–Macaulay. -/
public theorem isCohenMacaulay_fiber_of_syntomic {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : Syntomic f) (y : Y) : IsCohenMacaulay (f.fiber y) := by
  have hsyn : Syntomic (f.fiberToSpecResidueField y) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (@Syntomic : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)) hf
  exact isCohenMacaulay_of_syntomic_over_field (k := ↥(Y.residueField y))
    (f.fiberToSpecResidueField y) hsyn

/-- A syntomic morphism is a Cohen–Macaulay morphism. -/
public theorem isCohenMacaulay_of_syntomic {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : Syntomic f)
    (hfib : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) : f.IsCohenMacaulay hfib := by
  intro x
  have _ : IsLocallyNoetherian (f.fiber (f x)) := hfib (f x)
  have _ : Flat f := flat hf
  refine ⟨?_, ?_⟩
  · change (f.stalkMap x).hom.Flat
    exact Flat.stalkMap f x
  · obtain ⟨-, hstalk⟩ :=
      ((isCohenMacaulay_tfae_stalk (f.fiber (f x))).out 1 2 rfl rfl).mp
        (isCohenMacaulay_fiber_of_syntomic hf (f x))
    obtain ⟨_, hCM⟩ := hstalk (f.asFiber x)
    exact hCM

end AlgebraicGeometry
