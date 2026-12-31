/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/SeparatedCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# A disjoint union of separated schemes is separated

## Main results

* `AlgebraicGeometry.Scheme.isSeparated_sigma`: the statement for separated schemes.
* `AlgebraicGeometry.Scheme.isSeparated_sigma_of_isAffine`: the case of affine schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry

/-- The canonical morphism `Y a ×_{⊤} Y b ⟶ (∐ Y) ×_{⊤} (∐ Y)` induced by the two coproduct
injections. -/
noncomputable def sigmaTerminalPullbackMap {σ : Type v} [Small.{u} σ] (Y : σ → Scheme.{u})
    (a b : σ) :
    pullback (Sigma.ι Y a ≫ terminal.from (∐ Y)) (Sigma.ι Y b ≫ terminal.from (∐ Y)) ⟶
      pullback (terminal.from (∐ Y)) (terminal.from (∐ Y)) :=
  pullback.map _ _ _ _ (Sigma.ι Y a) (Sigma.ι Y b) (𝟙 _) (Category.comp_id _) (Category.comp_id _)

namespace Scheme

/-- A scheme isomorphic to a separated one is separated. -/
theorem isSeparated_of_iso {X X' : Scheme.{u}} (e : X ≅ X') (hX : X.IsSeparated) :
    X'.IsSeparated := by
  have := hX
  refine ⟨?_⟩
  rw [← terminal.comp_from e.inv]
  infer_instance

/-- A disjoint union of separated schemes is a separated scheme. -/
theorem isSeparated_sigma {σ : Type v} [Small.{u} σ] (Y : σ → Scheme.{u})
    (hY : ∀ j, (Y j).IsSeparated) : (∐ Y).IsSeparated := by
  refine ⟨⟨?_⟩⟩
  refine IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeftRight (sigmaOpenCover Y) (sigmaOpenCover Y)
      (terminal.from (∐ Y)) (terminal.from (∐ Y))) ?_
  rintro ⟨a, b⟩
  change IsClosedImmersion
    (pullback.snd (pullback.diagonal (terminal.from (∐ Y))) (sigmaTerminalPullbackMap Y a b))
  by_cases hab : a = b
  · subst hab
    have hoi : IsOpenImmersion (Sigma.ι Y a) := (sigmaOpenCover Y).map_prop a
    have hd : IsClosedImmersion (pullback.diagonal (terminal.from (Y a))) :=
      (hY a).isSeparated_terminal_from.isClosedImmersion_diagonal
    rw [← terminal.comp_from (Sigma.ι Y a), pullback.diagonal_comp,
      MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion,
      MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion] at hd
    exact hd
  · have he : IsEmpty ↑(pullback (pullback.diagonal (terminal.from (∐ Y)))
        (sigmaTerminalPullbackMap Y a b)) :=
      ⟨fun x ↦ (isEmpty_pullback_sigmaι_of_ne Y hab).elim
        ((pullbackDiagonalMapIdIso (Sigma.ι Y a) (Sigma.ι Y b) (terminal.from (∐ Y))).hom x)⟩
    infer_instance

/-- A disjoint union of affine schemes is a separated scheme. -/
theorem isSeparated_sigma_of_isAffine {σ : Type v} [Small.{u} σ] (Y : σ → Scheme.{u})
    (hY : ∀ j, IsAffine (Y j)) : (∐ Y).IsSeparated :=
  isSeparated_sigma Y fun j ↦ have := hY j; inferInstance

end Scheme

end AlgebraicGeometry
