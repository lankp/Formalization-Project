/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjStandardOpenCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjBasicOpen

/-!
# Standard open coverings of the homogeneous spectrum

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring. A standard open covering of `D₊(f)` is a finite family of
standard opens `D₊(gᵢ)` with union `D₊(f)`, where `f` and all `gᵢ` are homogeneous of positive
degree. A quasi-compact open of `Proj 𝒜` is a finite union of standard opens of elements of one
positive degree.

## Main definitions

* `AlgebraicGeometry.Proj.CommonDegreeCover`: A finite standard-open cover of an open `Y ⊆ Proj 𝒜`
  defined by homogeneous elements of one common positive degree.

## Main results

* `AlgebraicGeometry.Proj.exists_common_degree_finite_basicOpen_cover`: A quasi-compact open of
  `Proj 𝒜` has a finite cover by standard opens defined by homogeneous elements of one common
  positive degree.

## References

* [Stacks Project, Tag 01M5](https://stacks.math.columbia.edu/tag/01M5)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
-/

@[expose] public section

namespace AlgebraicGeometry.Proj

universe u w

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- A finite standard-open cover of an open `Y ⊆ Proj 𝒜` defined by homogeneous elements of one
common positive degree. -/
structure CommonDegreeCover (Y : (Proj 𝒜).Opens) where
  /-- The common degree of the defining elements. -/
  degree : ℕ
  /-- The common degree is positive. -/
  degree_pos : 0 < degree
  /-- The finite family of elements defining the standard opens. -/
  sections : Finset A
  /-- Every defining element is homogeneous of the common degree. -/
  sections_mem : ∀ f ∈ sections, f ∈ 𝒜 degree
  /-- The intersections with the standard opens cover `Y`. -/
  iSup_basicOpen_inf_eq :
    (⨆ f ∈ sections, Proj.basicOpen 𝒜 f ⊓ Y) = Y

/-- A quasi-compact open of `Proj 𝒜` has a finite cover by standard opens defined by homogeneous
elements of one common positive degree. See also [EGA, IV 18.12.17]. -/
theorem exists_common_degree_finite_basicOpen_cover
    (Y : (Proj 𝒜).Opens) (hY : IsCompact (Y : Set (Proj 𝒜))) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : Finset A,
      (∀ f ∈ s, f ∈ 𝒜 d) ∧
        Y = ⨆ f ∈ s, Proj.basicOpen 𝒜 f ⊓ Y := by
  classical
  choose n g hn hg hxg _ using fun x : Y ↦
    ProjectiveSpectrum.exists_homogeneous_basicOpen_le 𝒜 x.2
  obtain ⟨t, ht⟩ := hY.elim_finite_subcover (fun x ↦ (Proj.basicOpen 𝒜 (g x) : Set (Proj 𝒜)))
    (fun x ↦ (Proj.basicOpen 𝒜 (g x)).isOpen) fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩
  have hd : 0 < ∏ x ∈ t, n x := Finset.prod_pos fun x _ ↦ hn x
  have hdvd : ∀ x ∈ t, n x ∣ ∏ x ∈ t, n x := fun x hx ↦ Finset.dvd_prod_of_mem n hx
  refine ⟨∏ x ∈ t, n x, hd, t.image fun x ↦ g x ^ ((∏ x ∈ t, n x) / n x), fun f hf ↦ ?_,
    le_antisymm (fun x hx ↦ ?_) (iSup_le fun _ ↦ iSup_le fun _ ↦ inf_le_right)⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
    simpa [Nat.div_mul_cancel (hdvd x hx)] using
      SetLike.pow_mem_graded ((∏ x ∈ t, n x) / n x) (hg x)
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    simp only [TopologicalSpace.Opens.mem_iSup]
    refine ⟨_, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_, hx⟩
    rwa [Proj.basicOpen_pow 𝒜 _ _ (Nat.div_pos (Nat.le_of_dvd hd (hdvd y hy)) (hn y))]

end AlgebraicGeometry.Proj
