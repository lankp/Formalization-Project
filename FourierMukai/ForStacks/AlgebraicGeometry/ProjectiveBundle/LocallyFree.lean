/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantRank
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.AffineStratification.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FibreProjectiveSpace

/-!
# The projective bundle of a vector bundle of varying rank

Let `E` be a finite locally free module on a scheme `X`; its rank may vary.  The rank is constant on
the members of an open covering, and over such an open set `𝐏(E)` is the projective bundle of the
restriction of `E`.  Hence `𝐏(E) ⟶ X` is smooth and surjective if no fibre of `E` is zero.

## Main results

* `Stacks.RelativeProj.exists_isPullback_projectiveBundleToBase_ι`: near a point `x` the projection
  `𝐏(E) ⟶ X` is that of the projective bundle of a module of constant rank, the rank at `x`.
* `Stacks.RelativeProj.smooth_projectiveBundleToBase` and
  `Stacks.RelativeProj.surjective_projectiveBundleToBase`: if the fibres of `E` are nonzero, then
  `𝐏(E) ⟶ X` is smooth and surjective.

## References

* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)

## Tags

projective bundle, vector bundle, rank
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Stacks.RelativeProj

variable {X : Scheme.{u}} (E : X.Modules)

/-- The projection `𝐏(E) ⟶ X` is surjective for a module `E` that is locally free of constant rank
`n + 1`: its fibres are projective spaces over fields. -/
theorem surjective_projectiveBundleToBase_of_rank [E.IsQuasicoherent] (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (n + 1)] :
    Surjective (projectiveBundleToBase X E) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨φ, sq, -⟩ := Stacks.ProjectiveBundleFibre.exists_isPullback_projectiveBundle E n x
  obtain ⟨z⟩ := nonempty_proj (X.residueField x) n
  refine ⟨φ z, ?_⟩
  rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply x _

variable [SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

/-- Let `E` be a finite locally free module on `X` and `x` a point of `X`.  The set `U` of the
points where `E` has the same rank `r` as at `x` is open (Stacks, Tag 01C9), and over `U` the
projection `𝐏(E) ⟶ X` is that of the projective bundle of a module locally free of rank `r`. -/
theorem exists_isPullback_projectiveBundleToBase_ι (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (F : U.toScheme.Modules) (_ : F.IsQuasicoherent)
      (_ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F (E.fiberRank x))
      (g : projectiveBundle U.toScheme F ⟶ projectiveBundle X E),
      IsPullback (projectiveBundleToBase U.toScheme F) g U.ι (projectiveBundleToBase X E) := by
  have hr := ((FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae E).out 4 5).1 ‹_›
  let U : X.Opens := ⟨E.fiberRank ⁻¹' {E.fiberRank x}, hr.2.2.isOpen_fiber _⟩
  have h := E.isFiniteLocallyFreeOfRank_restrict_of_fiberRank_eq U _ fun _ hy ↦ hy
  have := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (E.restrict U.ι)
    (E.fiberRank x)
  exact ⟨U, rfl, E.restrict U.ι, inferInstance, h, _,
    isPullback_projectiveBundleToBase_baseChange U.ι E (E.restrict U.ι)
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app E)⟩

/-- The projection `𝐏(E) ⟶ X` of the projective bundle of a finite locally free module `E` with
nonzero fibres is smooth. -/
theorem smooth_projectiveBundleToBase (hE : ∀ x, E.fiberRank x ≠ 0) :
    Smooth (projectiveBundleToBase X E) := by
  have := isZariskiLocalAtTarget_smooth.{u}
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x ↦ ?_
  obtain ⟨U, hU, F, _, hF, g, sq⟩ := exists_isPullback_projectiveBundleToBase_ι E x
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hE x)
  rw [hn] at hF
  have := Stacks.ProjectiveBundleFibre.smooth_projectiveBundleToBase F n
  have h := isPullback_morphismRestrict (projectiveBundleToBase X E) U
  exact ⟨U, hU, IsPullback.isoIsPullback_hom_fst _ _ h sq ▸ inferInstance⟩

/-- The projection `𝐏(E) ⟶ X` of the projective bundle of a finite locally free module `E` with
nonzero fibres is surjective. -/
theorem surjective_projectiveBundleToBase (hE : ∀ x, E.fiberRank x ≠ 0) :
    Surjective (projectiveBundleToBase X E) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, F, _, hF, g, sq⟩ := exists_isPullback_projectiveBundleToBase_ι E x
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hE x)
  rw [hn] at hF
  obtain ⟨z, hz⟩ := (surjective_projectiveBundleToBase_of_rank F n).surj ⟨x, hU⟩
  exact ⟨g z, by rw [← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply, hz]; rfl⟩

end Stacks.RelativeProj
