/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/Proj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Preliminaries.SetTheory.Cutoff
import Preliminaries.SetTheory.Affine

/-!
# The size of the projective spectrum of a graded ring

## Main results

* `Cardinal.mk_homogeneousLocalizationAway_le`: a bound for the ring of elements of degree zero of a
  localization.
* `AlgebraicGeometry.Scheme.size_Proj_le`: `(Proj 𝒜).size ≤ max ℵ₀ #A` for a graded ring `A`.

## References

* [Stacks Project, Tag 000P](https://stacks.math.columbia.edu/tag/000P)
* [Stacks Project, Tag 000Q](https://stacks.math.columbia.edu/tag/000Q)
-/

@[expose] public section

open AlgebraicGeometry Cardinal CategoryTheory HomogeneousLocalization

universe u

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

namespace Cardinal

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The elements of degree zero of the localization of a graded ring `A` at the powers of `f`
number at most `max ℵ₀ #A`. -/
theorem mk_homogeneousLocalizationAway_le (f : A) :
    #(HomogeneousLocalization.Away 𝒜 f) ≤ max ℵ₀ #A :=
  (mk_le_of_injective
      (HomogeneousLocalization.val_injective (𝒜 := 𝒜) (x := Submonoid.powers f))).trans
    (Cardinal.mk_le_of_isLocalization (Submonoid.powers f) _)

omit [CommRing A] [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The homogeneous parts of positive degree of a graded ring `A` have together at most
`max ℵ₀ #A` elements. -/
theorem mk_sigma_pnat_graded_le : #(Σ i : ℕ+, 𝒜 i) ≤ max ℵ₀ #A := by
  have e : (Σ i : ULift.{u} ℕ+, (𝒜 (i.down : ℕ) : Type u)) ≃ Σ i : ℕ+, (𝒜 (i : ℕ) : Type u) :=
    Equiv.sigmaCongrLeft (β := fun i : ℕ+ ↦ (𝒜 (i : ℕ) : Type u)) Equiv.ulift
  rw [← mk_congr e]
  calc #(Σ i : ULift.{u} ℕ+, (𝒜 (i.down : ℕ) : Type u))
      = Cardinal.sum (fun i : ULift.{u} ℕ+ ↦ #(𝒜 (i.down : ℕ))) := mk_sigma _
    _ ≤ #(ULift.{u} ℕ+) * ⨆ i : ULift.{u} ℕ+, #(𝒜 (i.down : ℕ)) := sum_le_mk_mul_iSup _
    _ ≤ max ℵ₀ #A * max ℵ₀ #A :=
        mul_le_mul (mk_le_aleph0.trans (le_max_left _ _))
          (ciSup_le' fun _ ↦ (mk_le_of_injective Subtype.val_injective).trans
            (le_max_right _ _)) (by positivity) (by positivity)
    _ = max ℵ₀ #A := mul_eq_self (le_max_left _ _)

end Cardinal

namespace AlgebraicGeometry

/-- The projective spectrum of a graded ring `A` has size at most `max ℵ₀ #A`. -/
theorem Scheme.size_Proj_le : (Proj 𝒜).size ≤ max ℵ₀ #A := by
  have : Nonempty (Proj.affineOpenCover 𝒜).openCover.I₀ :=
    ⟨⟨1, (0 : A), zero_mem _⟩⟩
  refine (Scheme.size_le_of_iSup_eq_top
    (fun i ↦ ((Proj.affineOpenCover 𝒜).openCover.f i).opensRange)
    (Proj.affineOpenCover 𝒜).openCover.iSup_opensRange).trans
    (max_le (Cardinal.mk_sigma_pnat_graded_le 𝒜) (ciSup_le' fun i ↦ ?_))
  rw [← Scheme.size_congr ((Proj.affineOpenCover 𝒜).openCover.f i).isoOpensRange]
  change (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (i.2 : A)))).size ≤ max ℵ₀ #A
  rw [Scheme.size_Spec]
  exact max_le (le_max_left _ _) (Cardinal.mk_homogeneousLocalizationAway_le 𝒜 _)

end AlgebraicGeometry
