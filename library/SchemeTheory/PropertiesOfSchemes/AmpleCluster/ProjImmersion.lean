/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCluster/ProjImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion
public import Preliminaries.CommutativeAlgebra.GradedSections.Avoidance
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Finite sets in a common affine open: the `Proj` case

A finite set of points of a scheme immersed in the `Proj` of an `ℕ`-graded ring lies in a single
affine open; this is part (4) of [Stacks, Tag 01ZY].

## Main results

* `DCAG.AmpleCluster.exists_isAffineOpen_basicOpen_of_finite`: a finite set of points of `Proj 𝒮`
  lies in a single affine `D₊(f)`.

## References

* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 00JS](https://stacks.math.columbia.edu/tag/00JS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v

namespace DCAG.AmpleCluster

/-- **Finitely many points of `Proj 𝒮` lie in a single affine `D₊(f)`.** For a finite set `T` of
points of `Proj 𝒮` there is `f : S` such that `D₊(f)` is an affine open containing `T`. -/
theorem exists_isAffineOpen_basicOpen_of_finite {S : Type u} {σ : Type v} [CommRing S]
    [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
    {T : Set (Proj 𝒮)} (hT : T.Finite) :
    ∃ f : S, IsAffineOpen (Proj.basicOpen 𝒮 f) ∧
      T ⊆ (Proj.basicOpen 𝒮 f : Set (Proj 𝒮)) := by
  classical
  obtain ⟨d, f, hd, hfd, -, hf⟩ :=
    DCAG.GradedAvoidance.exists_homogeneous_pos_forall_notMem 𝒮
      (fun x : Proj 𝒮 => x.asHomogeneousIdeal.toIdeal) hT.toFinset
      (fun x _ => x.asHomogeneousIdeal.isHomogeneous) (fun x _ => x.isPrime)
      (HomogeneousIdeal.irrelevant 𝒮).toIdeal (HomogeneousIdeal.irrelevant 𝒮).isHomogeneous
      le_rfl (fun x _ => x.not_irrelevant_le)
  exact ⟨f, Proj.isAffineOpen_basicOpen 𝒮 f hfd hd,
    fun x hx => (Proj.mem_basicOpen 𝒮 f x).mpr (hf x (hT.mem_toFinset.mpr hx))⟩

end DCAG.AmpleCluster

end
