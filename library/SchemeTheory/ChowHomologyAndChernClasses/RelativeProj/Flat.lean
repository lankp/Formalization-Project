/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.LocalAtBase

/-!
# `Proj` is flat over the degree-zero part

## Main results

* `AlgebraicGeometry.Proj.flat_toSpecZero_of_flat_away`: `Proj 𝒜` is flat over `Spec (𝒜 0)` as soon
  as all of its standard affine charts are.

## References

* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

universe u

namespace AlgebraicGeometry.Proj

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- `Proj 𝒜` is flat over `Spec (𝒜 0)` as soon as all of its standard affine charts are. -/
theorem flat_toSpecZero_of_flat_away {ι : Type*} (g : ι → A) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hg : ∀ i, g i ∈ 𝒜 (m i))
    (hadj : Algebra.adjoin (𝒜 0) (Set.range g) = ⊤)
    (hflat : ∀ i, Module.Flat (𝒜 0) (Away 𝒜 (g i))) :
    Flat (Proj.toSpecZero 𝒜) := by
  have hsrc : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
  have := hsrc.toRespects
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Flat) _
    (Proj.iSup_basicOpen_eq_top' 𝒜 g (fun i ↦ ⟨_, hg i⟩) hadj)]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat)
    (Proj.basicOpenIsoSpec 𝒜 (g i) (hg i) (hm i)).inv, ← Category.assoc,
    ← Proj.awayι, Proj.awayι_toSpecZero, HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr (hflat i)

end AlgebraicGeometry.Proj
