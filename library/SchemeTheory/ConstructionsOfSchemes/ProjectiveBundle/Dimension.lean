/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.FibreProjectiveSpace
public import SchemeTheory.PropertiesOfSchemes.FlatFibres
import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic

/-!
# The dimension of a projective bundle

## Main results

* `DCAG.RelativeProj.topologicalKrullDim_projectiveBundle`: the projective bundle of a finite
  locally free module of rank $n + 1$ on a locally Noetherian scheme $X$ has dimension
  $\dim X + n$.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A flat morphism with nonempty fibres of constant dimension $n$ raises the dimension by $n$. -/
theorem topologicalKrullDim_eq_add_of_flat {A B : Scheme.{u}} [IsLocallyNoetherian A]
    [IsLocallyNoetherian B] (φ : A ⟶ B) [Flat φ] (n : ℕ)
    (h : ∀ b, topologicalKrullDim (φ.fiber b) = n) :
    topologicalKrullDim A = topologicalKrullDim B + n := by
  rw [topologicalKrullDim_eq_iSup_add_topologicalKrullDim_fiber_of_flat φ,
    topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
  simp_rw [h]
  cases isEmpty_or_nonempty B with
  | inl hB => simp
  | inr hB =>
    choose d hd using fun b : B ↦ show ∃ d : ℕ∞, ringKrullDim (B.presheaf.stalk b) = d from
      ⟨_, (WithBot.coe_unbot _ (ringKrullDim_eq_bot_iff_subsingleton.not.2
        (not_subsingleton _))).symm⟩
    simp_rw [hd]
    have hs (f : B → ℕ∞) : ⨆ b, (f b : WithBot ℕ∞) = ((⨆ b, f b : ℕ∞) : WithBot ℕ∞) :=
      (WithBot.coe_iSup (OrderTop.bddAbove _)).symm
    rw [hs, ← WithBot.coe_natCast, ← WithBot.coe_add, ENat.iSup_add]
    simp_rw [← WithBot.coe_add]
    exact hs _

end AlgebraicGeometry

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (n : ℕ)
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (n + 1)]

/-- The fibres of a projective bundle of rank $n + 1$ have dimension $n$. -/
theorem topologicalKrullDim_fiber_projectiveBundleToBase (y : X) :
    topologicalKrullDim ((projectiveBundleToBase X E).fiber y) = n := by
  obtain ⟨φ, sq, -⟩ := DCAG.ProjectiveBundleFibre.exists_isPullback_projectiveBundle E n y
  let e := sq.isoPullback
  rw [show topologicalKrullDim ((projectiveBundleToBase X E).fiber y) = _ from
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm]
  simpa using DCAG.ProjectiveSpace.topologicalKrullDim_proj_fin (X.residueField y) (r := n + 1)
    n.succ_pos

/-- **The dimension of a projective bundle** of rank $n + 1$ on a locally Noetherian scheme $X$ is
$\dim X + n$. -/
theorem topologicalKrullDim_projectiveBundle [IsLocallyNoetherian X] :
    topologicalKrullDim (projectiveBundle X E) = topologicalKrullDim X + n := by
  have := DCAG.ProjectiveBundleFibre.smooth_projectiveBundleToBase E n
  have := LocallyOfFiniteType.isLocallyNoetherian (projectiveBundleToBase X E)
  exact topologicalKrullDim_eq_add_of_flat (projectiveBundleToBase X E) n
    (topologicalKrullDim_fiber_projectiveBundleToBase E n)

end DCAG.RelativeProj
