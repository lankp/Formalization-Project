/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.DifferentialGraded.SemiFree
public import StacksFrontier.Algebra.DifferentialGraded.Module.Bijective
public import StacksFrontier.Algebra.DifferentialGraded.Module.DGCategory

/-!
# Lifting homogeneous maps out of a semi-free module through a surjection

Let `B` be a differential graded algebra and `F` a semi-free right differential graded
`B`-module [Avr98, §1.3].  The underlying graded `B`-module of `F` is free, so every homogeneous
`B`-linear map `F → V` of degree `n`, not required to commute with the differentials, lifts
through every surjective homomorphism `β : U ⟶ V` of differential graded modules to a homogeneous
`B`-linear map `F → U` of degree `n`.

## Main results

* `DifferentialGradedModule.basisLift_apply_basis`: a right `B`-linear map out of a module with a
  basis is the map prescribed by its values on the basis.
* `DifferentialGradedModule.IsSemiFree.exists_homogeneousMap_comp_eq`: homogeneous maps out of a
  semi-free module lift through a surjection.

## Implementation notes

Homogeneous maps are AxiomMath's `DifferentialGradedModule.HomogeneousMap`: the `R`-linear maps
raising degrees by `n` and commuting with the right action of `B`.  The lifting is the map
prescribed on the basis (`DifferentialGradedModule.basisLift`) by homogeneous preimages of the
values of the given map; a surjective homomorphism is surjective on each homogeneous component by
`DifferentialGradedModule.Hom.exists_mem_grading_of_surjective` of AxiomMath.  Only the basis of a
semi-free module is used, not its boundedness.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §1.3 and Corollary 6.2.4.

## Tags

differential graded module, semi-free, homogeneous map, lifting
-/

public section

universe u v w w' w''

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, v} R}

/-- A map out of `M` commuting with sums and with the right action of `B` is the map prescribed
by its values on a basis of the right `B`-module underlying `M`. -/
theorem basisLift_apply_basis {Λ : Type w'} {M : DifferentialGradedModule.{u, v, w} B}
    {N : DifferentialGradedModule.{u, v, w''} B} {e : Λ → M.M}
    (hb : Function.Bijective (basisSum M e)) (f : M.M →ₗ[R] N.M)
    (hf : ∀ (a : B.A) (x : M.M), f (MulOpposite.op a • x) = MulOpposite.op a • f x) (x : M.M) :
    basisLift hb (fun l ↦ f (e l)) x = f x := by
  conv_rhs => rw [← basisSum_basisRepr hb x, basisSum_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun l _ ↦ (hf _ _).symm

/-- **Homogeneous maps out of a semi-free module lift through a surjection**: if `F` is semi-free
and `β : U ⟶ V` is a surjective homomorphism of differential graded modules, every homogeneous
right `B`-linear map `f : F → V` of degree `n` is `β ∘ g` for a homogeneous right `B`-linear map
`g : F → U` of degree `n`.  The maps need not commute with the differentials.

This is the lifting property of the free graded module underlying `F`: the functor
$\operatorname{Hom}_B(F,-)$ of graded maps preserves surjections. -/
theorem IsSemiFree.exists_homogeneousMap_comp_eq {F U V : DifferentialGradedModule.{u, v, w} B}
    [F.IsSemiFree] (β : U ⟶ V) (hβ : Function.Surjective β.toFun) {n : ℤ}
    (f : HomogeneousMap B F V n) :
    ∃ g : HomogeneousMap B F U n, β.toFun ∘ₗ g.1 = f.1 := by
  obtain ⟨-, Λ, deg, e, he, hb⟩ := isSemiFree_iff.1 ‹F.IsSemiFree›
  choose u hu hβu using fun l ↦
    Hom.exists_mem_grading_of_surjective hβ (f.2.1 (deg l) (e l) (he l))
  refine ⟨⟨(basisLift hb u).restrictScalars R, fun _ _ hx ↦ basisLift_mem_grading hb he hu hx,
    fun a x ↦ map_smul (basisLift hb u) (MulOpposite.op a) x⟩, LinearMap.ext fun x ↦ ?_⟩
  change β.toFun (basisLift hb u x) = f.1 x
  rw [β.toFun_basisLift hb, ← basisLift_apply_basis hb f.1 f.2.2]
  exact basisLift_congr hb fun l _ ↦ hβu l

end DifferentialGradedModule
