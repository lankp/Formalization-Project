/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeContinuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import SchemeTheory.EtaleCohomology.GlobalSectionsClosed.InverseImage

/-!
# Base change is a continuous functor of small étale sites

## Main results

* `DCAG.EtaleCohomology.smallEtaleBaseChange_isContinuous`: base change of étale schemes is
  continuous.

## References

* [Stacks Project, Tag 04DK](https://stacks.math.columbia.edu/tag/04DK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace DCAG.EtaleCohomology

/-- Base change `W ↦ W ×_Y X` of étale schemes preserves finite limits. -/
instance smallEtaleBaseChange_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (smallEtaleBaseChange f) := by
  let P : MorphismProperty Scheme.{u} := @Etale
  let : P.HasPullbacksAlong f := ⟨fun _ _ ↦ inferInstance⟩
  let : P.IsStableUnderBaseChangeAlong f :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  let F := smallEtaleBaseChange f
  let G := Scheme.Etale.forget Y
  let H := Scheme.Etale.forget X
  have hcomp : G ⋙ Over.pullback f = F ⋙ H := rfl
  let : PreservesLimitsOfShape WalkingCospan (F ⋙ H) := by
    rw [← hcomp]
    infer_instance
  let : PreservesLimitsOfShape WalkingCospan F :=
    preservesLimitsOfShape_of_reflects_of_preserves F H
  let : PreservesLimit (Functor.empty.{0} Y.Etale) (F ⋙ H) := by
    rw [← hcomp]
    infer_instance
  let : PreservesLimit (Functor.empty.{0} Y.Etale) F :=
    preservesLimit_of_reflects_of_preserves F H
  let : PreservesLimitsOfShape (Discrete PEmpty.{1}) F :=
    preservesLimitsOfShape_pempty_of_preservesTerminal F
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks F

/-- Base change `W ↦ W ×_Y X` of étale schemes is representably flat. -/
instance smallEtaleBaseChange_representablyFlat {X Y : Scheme.{u}} (f : X ⟶ Y) :
    RepresentablyFlat (smallEtaleBaseChange f) :=
  flat_of_preservesFiniteLimits _

/-- Base change `W ↦ W ×_Y X` is a continuous functor of small étale sites. -/
instance smallEtaleBaseChange_isContinuous {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtaleBaseChange f).IsContinuous
      (smallEtaleTopology Y) (smallEtaleTopology X) := by
  let P : MorphismProperty Scheme.{u} := @Etale
  let : P.IsMultiplicative := inferInstance
  let : P.IsStableUnderBaseChange := inferInstance
  let : P.HasPullbacksAlong f := ⟨fun _ _ ↦ inferInstance⟩
  let : P.IsStableUnderBaseChangeAlong f :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  let F := smallEtaleBaseChange f
  let G := Scheme.Etale.forget Y
  let H := Scheme.Etale.forget X
  let : G.LocallyCoverDense (Scheme.etaleTopology.over Y) := by
    change (MorphismProperty.Over.forget P ⊤ Y).LocallyCoverDense _
    infer_instance
  let : H.LocallyCoverDense (Scheme.etaleTopology.over X) := by
    change (MorphismProperty.Over.forget P ⊤ X).LocallyCoverDense _
    infer_instance
  let : PreservesFiniteLimits F := smallEtaleBaseChange_preservesFiniteLimits f
  let : RepresentablyFlat F := smallEtaleBaseChange_representablyFlat f
  rw [Functor.isContinuous_iff_coverPreserving]
  refine ⟨fun {U S} hS ↦ ?_⟩
  have h := (CoverPreserving.of_isContinuous (F := Over.pullback f)
    (J := Scheme.etaleTopology.over Y) (K := Scheme.etaleTopology.over X)).cover_preserve
      ((Functor.mem_restrictedTopology_iff (G := G) (K := Scheme.etaleTopology.over Y)).1 hS)
  rw [← Sieve.functorPushforward_comp] at h
  have h' : (S.functorPushforward F).functorPushforward H ∈
      Scheme.etaleTopology.over X ((F ⋙ H).obj U) := by
    rw [← Sieve.functorPushforward_comp]
    exact h
  exact (Functor.mem_restrictedTopology_iff (G := H) (K := Scheme.etaleTopology.over X)).2 h'

end DCAG.EtaleCohomology
