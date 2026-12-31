/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCluster/ProjImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Preliminaries.CommutativeAlgebra.GradedSections.Avoidance

/-!
# Finite sets in an affine open of `Proj`

## Main results

* `DCAG.AmpleCluster.exists_isAffineOpen_basicOpen_of_finite`: a finite set of points of `Proj 𝒮`
  lies in an affine `D₊(f)`, as used for part (4) of [Stacks, Tag 01ZY].

## References

* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 00JS](https://stacks.math.columbia.edu/tag/00JS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v

namespace DCAG.AmpleCluster

/-- A finite set of points of `Proj 𝒮` lies in an affine open `D₊(f)`. -/
theorem exists_isAffineOpen_basicOpen_of_finite {S : Type u} {σ : Type v} [CommRing S]
    [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
    {T : Set (Proj 𝒮)} (hT : T.Finite) :
    ∃ f : S, IsAffineOpen (Proj.basicOpen 𝒮 f) ∧
      T ⊆ (Proj.basicOpen 𝒮 f : Set (Proj 𝒮)) := by
  classical
  obtain ⟨d, f, hd, hfd, -, hf⟩ :=
    DCAG.GradedAvoidance.exists_homogeneous_pos_forall_notMem 𝒮
      (fun x : Proj 𝒮 ↦ x.asHomogeneousIdeal.toIdeal) hT.toFinset
      (fun x _ ↦ x.asHomogeneousIdeal.isHomogeneous) (fun x _ ↦ x.isPrime)
      (HomogeneousIdeal.irrelevant 𝒮).toIdeal (HomogeneousIdeal.irrelevant 𝒮).isHomogeneous
      le_rfl (fun x _ ↦ x.not_irrelevant_le)
  exact ⟨f, Proj.isAffineOpen_basicOpen 𝒮 f hfd hd,
    fun x hx ↦ (Proj.mem_basicOpen 𝒮 f x).mpr (hf x (hT.mem_toFinset.mpr hx))⟩

end DCAG.AmpleCluster
