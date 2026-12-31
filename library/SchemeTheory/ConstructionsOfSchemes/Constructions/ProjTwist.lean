/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf

/-!
# Twists on the homogeneous spectrum

For a nonnegatively graded ring `A`, the `n`-th twist `𝒪_{Proj A}(n)` of the structure sheaf is the
sheaf associated to the graded module `A(n)`, whose part of degree `i` is `A_{i + n}`. The `n`-th
twist of an `𝒪_{Proj A}`-module `ℱ` is `ℱ ⊗ 𝒪_{Proj A}(n)`.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.integerGrading`: A nonnegative grading, extended by
  zero to all integer degrees.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading`: The degree `i` part of the regular
  graded module shifted by `n` is `S_{i+n}`.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf`: The `n`-th twist of the structure sheaf
  on `Proj(S)`.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u w

variable {S : Type u} [CommRing S]

variable {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]

/-- The homogeneous component of an arbitrary additive-subgroup grading, regarded as a
`ℤ`-submodule of the underlying additive group. -/
def homogeneousSubmodule (𝒜 : ℕ → σ) (i : ℕ) : Submodule ℤ S where
  carrier := 𝒜 i
  zero_mem' := zero_mem (𝒜 i)
  add_mem' := fun ha hb ↦ add_mem ha hb
  smul_mem' := fun n _ ha ↦ zsmul_mem ha n

/-- An element lies in `homogeneousSubmodule 𝒜 i` if and only if it lies in `𝒜 i`. -/
@[simp] theorem mem_homogeneousSubmodule (𝒜 : ℕ → σ) (i : ℕ) (x : S) :
    x ∈ homogeneousSubmodule (S := S) 𝒜 i ↔ x ∈ 𝒜 i := Iff.rfl

/-- A nonnegative grading, extended by zero to all integer degrees. -/
def integerGrading (𝒜 : ℕ → σ) (i : ℤ) : Submodule ℤ S :=
  if 0 ≤ i then homogeneousSubmodule (S := S) 𝒜 i.toNat else ⊥

/-- In a nonnegative degree `i`, the extended grading is the degree `i` component of `𝒜`. -/
@[simp] theorem integerGrading_natCast (𝒜 : ℕ → σ) (i : ℕ) :
    integerGrading (S := S) 𝒜 i = homogeneousSubmodule (S := S) 𝒜 i := by
  simp [integerGrading]

/-- In a negative degree, the extended grading is zero. -/
@[simp] theorem integerGrading_neg (𝒜 : ℕ → σ) (i : ℤ) (hi : i < 0) :
    integerGrading (S := S) 𝒜 i = ⊥ := by
  simp [integerGrading, not_le.mpr hi]

/-- The degree `i` part of the regular graded module shifted by `n` is `S_{i+n}`. See also
[SGA, 6 VI 1.2]. -/
abbrev twistGrading (𝒜 : ℕ → σ) (n : ℤ) :
    ℤ → Submodule ℤ S := fun i ↦ integerGrading (S := S) 𝒜 (i + n)

/-- The degree `i` part of the twist by `n` is the degree `i + n` part of the extended grading. -/
@[simp] theorem twistGrading_apply (𝒜 : ℕ → σ) (n i : ℤ) :
    twistGrading (S := S) 𝒜 n i = integerGrading (S := S) 𝒜 (i + n) := rfl

/-- Extending a grading to `ℤ` by zero again decomposes the ring. -/
noncomputable instance integerGradingDecomposition
    (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    DirectSum.Decomposition (integerGrading (S := S) 𝒜) := by
  let 𝒜' : ℤ → Submodule ℤ S := integerGrading (S := S) 𝒜
  have hnat (n : ℕ) : 𝒜' n = homogeneousSubmodule (S := S) 𝒜 n := by
    simp [𝒜']
  have hbase : DirectSum.IsInternal (homogeneousSubmodule (S := S) 𝒜) := by
    change DirectSum.IsInternal 𝒜
    exact DirectSum.Decomposition.isInternal 𝒜
  have hi' : iSupIndep 𝒜' := by
    intro d
    by_cases hd : 0 ≤ d
    · rw [show 𝒜' d = homogeneousSubmodule (S := S) 𝒜 d.toNat by
        simp [𝒜', integerGrading, hd]]
      apply (hbase.submodule_iSupIndep d.toNat).mono_right
      refine iSup₂_le fun e he ↦ ?_
      by_cases he' : 0 ≤ e
      · rw [show 𝒜' e = homogeneousSubmodule (S := S) 𝒜 e.toNat by
          simp [𝒜', integerGrading, he']]
        exact le_iSup_of_le e.toNat (le_iSup_of_le (by lia : e.toNat ≠ d.toNat) le_rfl)
      · simp [𝒜', integerGrading, he']
    · simp [𝒜', integerGrading, hd]
  have hs' : iSup 𝒜' = ⊤ := top_unique <| hbase.submodule_iSup_eq_top.ge.trans <|
    iSup_le fun n ↦ (hnat n).ge.trans (le_iSup 𝒜' (n : ℤ))
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi' hs').chooseDecomposition

/-- Shifting a `ℤ`-grading by an integer again decomposes the ring. -/
noncomputable instance twistGradingDecomposition
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ) :
    DirectSum.Decomposition (twistGrading (S := S) 𝒜 n) := by
  let e : ℤ ≃ ℤ := Equiv.addRight n
  have h : DirectSum.IsInternal ((integerGrading (S := S) 𝒜) ∘ e) := by
    have h0 := DirectSum.Decomposition.isInternal (integerGrading (S := S) 𝒜)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h0 ⊢
    obtain ⟨hind, hsup⟩ := h0
    refine ⟨hind.comp e.injective, ?_⟩
    rw [← hsup]
    exact e.iSup_comp (g := integerGrading (S := S) 𝒜)
  exact (show DirectSum.IsInternal
    (fun i ↦ integerGrading (S := S) 𝒜 (i + n)) from h).chooseDecomposition

/-- The action of `ℕ` on `ℤ` by addition of the cast. -/
local instance : VAdd ℕ ℤ where
  vadd i j := (i : ℤ) + j

/-- Multiplication by a homogeneous element of degree `i` sends the part of degree `j` of `S(n)` to
that of degree `i + j`. -/
instance twistGradingGradedSMul
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ) :
    SetLike.GradedSMul 𝒜 (twistGrading (S := S) 𝒜 n) := by
  refine ⟨?_⟩
  intro i j a b ha hb
  change a * b ∈ integerGrading (S := S) 𝒜 ((i : ℤ) + j + n)
  by_cases hj : 0 ≤ j + n
  · have hb' : b ∈ 𝒜 (j + n).toNat := by simpa [twistGrading, integerGrading, hj] using hb
    have ht : 0 ≤ (i : ℤ) + j + n := by lia
    have heq : ((i : ℤ) + j + n).toNat = i + (j + n).toNat := by lia
    simpa [integerGrading, ht, heq, homogeneousSubmodule] using
      (SetLike.mul_mem_graded ha hb')
  · obtain rfl : b = 0 := by simpa [twistGrading, integerGrading, hj] using hb
    simp [integerGrading]

/-- The `n`-th twist of the structure sheaf on `Proj(S)`. -/
@[stacks 01MN "part (1), twist of the structure sheaf"]
noncomputable abbrev twistingSheaf
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ) :
    SheafOfModules.{u}
      ((sheafCompose (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒜))
        (forget₂ CommRingCat.{u} RingCat.{u})).obj
        (ProjectiveSpectrum.Proj.structureSheaf 𝒜)) :=
  associatedModuleSheaf 𝒜 (twistGrading (S := S) 𝒜 n)

end AlgebraicGeometry.ProjectiveSpectrum.Proj
