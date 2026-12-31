/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/QuasiIsoColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Preliminaries.MoreOnAlgebra.HomologyColimit

/-!
# Quasi-isomorphisms and colimits

In an abelian category in which colimits of shape `J` are exact, a colimit of quasi-isomorphisms of
shape `J` is a quasi-isomorphism.

## Main results

* `DCAG.HomologyColimit.isStableUnderColimitsOfShape_quasiIso`: the statement for colimit cocones.
* `DCAG.HomologyColimit.quasiIso_colimMap`: the statement for the chosen colimits.
* `DCAG.HomologyColimit.quasiIso_isStableUnderFilteredColimits`: filtered colimits in a
  Grothendieck abelian category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v

namespace DCAG.HomologyColimit

variable {A : Type v} [Category.{w} A] [Abelian A]

/-- If colimits of shape `J` are exact, then quasi-isomorphisms are stable under colimits of shape
`J`. -/
theorem isStableUnderColimitsOfShape_quasiIso {J : Type*} [Category J]
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] {ι : Type*} (c : ComplexShape ι) :
    (HomologicalComplex.quasiIso A c).IsStableUnderColimitsOfShape J where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ := by
    rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have := preservesColimitsOfShape_homologyFunctor (A := A) (J := J) c i
    set Φ := HomologicalComplex.homologyFunctor A c i with hΦ
    have hiso : ∀ j, IsIso ((Functor.whiskerRight f Φ).app j) := fun j ↦ by
      have : QuasiIso (f.app j) := hf j
      exact (quasiIsoAt_iff_isIso_homologyMap (f.app j) i).mp inferInstance
    exact (MorphismProperty.IsStableUnderColimitsOfShape.isomorphisms A J).condition
      (X₁ ⋙ Φ) (X₂ ⋙ Φ) (Φ.mapCocone c₁) (Φ.mapCocone c₂)
      (isColimitOfPreserves Φ h₁) (isColimitOfPreserves Φ h₂)
      (Functor.whiskerRight f Φ) hiso (Φ.map φ)
      (fun j ↦ by
        change Φ.map (c₁.ι.app j) ≫ Φ.map φ = Φ.map (f.app j) ≫ Φ.map (c₂.ι.app j)
        rw [← Φ.map_comp, ← Φ.map_comp, hφ j])

/-- If colimits of shape `J` are exact, then the map induced on the colimits by quasi-isomorphisms
between diagrams of shape `J` is a quasi-isomorphism. -/
theorem quasiIso_colimMap {J : Type*} [Category J] [HasColimitsOfShape J A]
    [HasExactColimitsOfShape J A] {ι : Type*} {c : ComplexShape ι}
    {X₁ X₂ : J ⥤ HomologicalComplex A c} (f : X₁ ⟶ X₂) (hf : ∀ j, QuasiIso (f.app j)) :
    QuasiIso (colimMap f) :=
  have := isStableUnderColimitsOfShape_quasiIso (A := A) (J := J) c
  MorphismProperty.colimMap (W := HomologicalComplex.quasiIso A c) f fun j ↦ hf j

/-- In a Grothendieck abelian category, quasi-isomorphisms are stable under filtered colimits. -/
instance quasiIso_isStableUnderFilteredColimits [IsGrothendieckAbelian.{w} A]
    {ι : Type*} (c : ComplexShape ι) :
    MorphismProperty.IsStableUnderFilteredColimits.{w, w}
      (HomologicalComplex.quasiIso A c) where
  isStableUnderColimitsOfShape _ _ _ := isStableUnderColimitsOfShape_quasiIso c

end DCAG.HomologyColimit
