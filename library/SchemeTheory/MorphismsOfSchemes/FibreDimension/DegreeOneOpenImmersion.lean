/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/DegreeOneOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Etale.OpenImmersionCriterion
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange

/-!
# Étale morphisms with fibres of degree at most one

## Main results

* `AlgebraicGeometry.isOpenImmersion_of_boundsFiberDegrees_one`: an étale morphism with fibres of
  degree at most one is an open immersion.
* `AlgebraicGeometry.surjective_diagonal_of_boundsFiberDegrees_one`: its diagonal is surjective.

## References

* [Stacks Project, Tag 025G](https://stacks.math.columbia.edu/tag/025G)
* [Stacks Project, Tag 03WU](https://stacks.math.columbia.edu/tag/03WU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The diagonal of an étale morphism with fibres of degree at most one is surjective. -/
theorem surjective_diagonal_of_boundsFiberDegrees_one [Etale f]
    (h : BoundsFiberDegrees f ((1 : ℕ) : ℤ)) :
    Surjective (pullback.diagonal f) := by
  have hbc : BoundsFiberDegrees (pullback.fst f f) ((1 : ℕ) : ℤ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun {_ _ : Scheme.{u}} (p : _ ⟶ _) ↦ BoundsFiberDegrees p ((1 : ℕ) : ℤ))
      (IsPullback.of_hasPullback f f).flip h
  have hcard := ((etale_boundsFiberDegrees_tfae (pullback.fst f f) 1).out 1 2).mp hbc
  refine ⟨fun z ↦ ?_⟩
  have hcp : ((pullback f f).fromSpecResidueField z) (IsLocalRing.closedPoint _) = z :=
    Scheme.fromSpecResidueField_apply z _
  have hgc : ((pullback f f).fromSpecResidueField z ≫ pullback.fst f f)
      (IsLocalRing.closedPoint _) = pullback.fst f f z :=
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg (fun y ↦ (pullback.fst f f) y) hcp)
  have hsub : Subsingleton (pullback ((pullback f f).fromSpecResidueField z ≫
      pullback.fst f f) (pullback.fst f f) : Scheme.{u}) :=
    Cardinal.le_one_iff_subsingleton.mp (by
      exact_mod_cast hcard _ ((pullback f f).fromSpecResidueField z ≫ pullback.fst f f))
  obtain ⟨p₁, -, hp₁⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (pullback f f).fromSpecResidueField z ≫ pullback.fst f f)
    (g := pullback.fst f f) (IsLocalRing.closedPoint _) z hgc
  obtain ⟨p₂, -, hp₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (pullback f f).fromSpecResidueField z ≫ pullback.fst f f)
    (g := pullback.fst f f) (IsLocalRing.closedPoint _)
    (pullback.diagonal f (pullback.fst f f z))
    (by rw [hgc, ← Scheme.Hom.comp_apply, pullback.diagonal_fst]; rfl)
  refine ⟨pullback.fst f f z, ?_⟩
  rw [← hp₂, Subsingleton.elim p₂ p₁]
  exact hp₁

/-- An étale morphism with fibres of degree at most one is an open immersion. -/
@[sga "1 I 5.1" "sufficiency"]
theorem isOpenImmersion_of_boundsFiberDegrees_one [Etale f]
    (h : BoundsFiberDegrees f ((1 : ℕ) : ℤ)) :
    IsOpenImmersion f := by
  have hui : UniversallyInjective f :=
    (UniversallyInjective.iff_diagonal f).mpr
      (surjective_diagonal_of_boundsFiberDegrees_one f h)
  have hand : UniversallyInjective f ∧ Etale f := ⟨hui, inferInstance⟩
  exact ((tfae_isOpenImmersion f).out 2 1).mp hand

end AlgebraicGeometry

end
