/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlternatingCech/HigherVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartFibreComplete
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementDistinct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Valuative.Criterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Preliminaries.CommutativeAlgebra.ExteriorPower.KoszulExact
public import Preliminaries.DerivedCategories.HomBicomplexCohomology
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.HomologicalAlgebra.AbutsToMap
public import Preliminaries.HomologicalAlgebra.AbutsToTransport
public import Preliminaries.HomologicalAlgebra.AbutsToVanishing
public import Preliminaries.HomologicalAlgebra.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Canonical
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Sections of a sheaf over an object covered by the empty sieve

## Main results

* `CategoryTheory.Sheaf.isZero_obj_of_bot_mem`: the sections of a sheaf over an object that is
  covered by the empty sieve form a zero object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.Sheaf

/-- The sections of a sheaf over an object that is covered by the empty sieve form a zero object. -/
theorem isZero_obj_of_bot_mem {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A : Type*} [Category A] [Preadditive A] (F : Sheaf J A) {V : C}
    (hV : (⊥ : Sieve V) ∈ J V) : IsZero (F.obj.obj (op V)) := by
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨_, -, hu⟩ := F.property (F.obj.obj (op V)) (⊥ : Sieve V) hV
    (fun _ _ hf ↦ hf.elim) (fun _ _ _ _ _ _ _ h₁ ↦ h₁.elim)
  exact (hu _ fun _ _ hf ↦ hf.elim).trans (hu _ fun _ _ hf ↦ hf.elim).symm

end CategoryTheory.Sheaf

end
