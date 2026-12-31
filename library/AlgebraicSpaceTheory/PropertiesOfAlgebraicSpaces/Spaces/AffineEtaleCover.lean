/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionAffine
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Coverings of objects of the big fppf site by affine objects

## Main results

* `AlgebraicGeometry.BigFppfOver.exists_affine_open_cover_of_openCover`: an open covering of the
  scheme of `T` by affine schemes, as a covering of `T` in the site.
* `AlgebraicGeometry.BigFppfOver.exists_affine_open_cover'`: every object has a covering by affine
  objects along open immersions.

## References

* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
* [Stacks Project, Tag 03FR](https://stacks.math.columbia.edu/tag/03FR)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open covering of the scheme of `T` by affine schemes is a covering of `T` in the big fppf
site, with the same index set. It is jointly surjective on points. -/
theorem exists_affine_open_cover_of_openCover (T : BigFppfOver B S hS)
    (c : Scheme.OpenCover.{u} ((toScheme B S hS).obj T)) (hc : ∀ i, IsAffine (c.X i)) :
    ∃ (V : c.I₀ → BigFppfOver B S hS) (π : ∀ i, V i ⟶ T),
      (∀ i, IsAffine ((toScheme B S hS).obj (V i))) ∧
      (∀ i, IsOpenImmersion ((toScheme B S hS).map (π i))) ∧
      Sieve.generate (Presieve.ofArrows V π) ∈ topology B S hS T ∧
      ∀ x : (toScheme B S hS).obj T, ∃ i y, (toScheme B S hS).map (π i) y = x := by
  have hsize (i : c.I₀) : B.Contains (c.X i) :=
    Scheme.size_lt_of_isOpenImmersion (c.f i) T.left.property
  let V (i : c.I₀) : BigFppfOver B S hS :=
    Over.mk (ObjectProperty.homMk (c.f i ≫ B.inclusion.map T.hom) : B.obj (hsize i) ⟶ B.obj hS)
  let π (i : c.I₀) : V i ⟶ T := Over.homMk (ObjectProperty.homMk (c.f i)) rfl
  refine ⟨V, π, fun i ↦ hc i, fun i ↦ inferInstanceAs (IsOpenImmersion (c.f i)), ?_,
    fun x ↦ c.exists_eq x⟩
  exact sieve_generate_ofArrows_mem_topology V π
    (Scheme.zariskiPrecoverage_le_fppfPrecoverage _ c.mem₀)

/-- Every object of the big fppf site over `S` has a covering by affine objects along open
immersions. -/
theorem exists_affine_open_cover (T : BigFppfOver B S hS) :
    ∃ (I : Type u) (V : I → BigFppfOver B S hS) (π : ∀ i, V i ⟶ T),
      (∀ i, IsAffine ((toScheme B S hS).obj (V i))) ∧
      (∀ i, IsOpenImmersion ((toScheme B S hS).map (π i))) ∧
      Sieve.generate (Presieve.ofArrows V π) ∈ topology B S hS T := by
  obtain ⟨V, π, hV, hπ, hc, -⟩ := exists_affine_open_cover_of_openCover B S hS T
    ((toScheme B S hS).obj T).affineCover fun i ↦ inferInstance
  exact ⟨_, V, π, hV, hπ, hc⟩

/-- Every object of the big fppf site over `S` has a covering by affine objects along open
immersions that is jointly surjective on points. -/
theorem exists_affine_open_cover' (T : BigFppfOver B S hS) :
    ∃ (I : Type u) (V : I → BigFppfOver B S hS) (π : ∀ i, V i ⟶ T),
      (∀ i, IsAffine ((toScheme B S hS).obj (V i))) ∧
      (∀ i, IsOpenImmersion ((toScheme B S hS).map (π i))) ∧
      Sieve.generate (Presieve.ofArrows V π) ∈ topology B S hS T ∧
      ∀ x : (toScheme B S hS).obj T, ∃ i y, (toScheme B S hS).map (π i) y = x := by
  obtain ⟨V, π, h⟩ := exists_affine_open_cover_of_openCover B S hS T
    ((toScheme B S hS).obj T).affineCover fun i ↦ inferInstance
  exact ⟨_, V, π, h⟩

end AlgebraicGeometry.BigFppfOver
