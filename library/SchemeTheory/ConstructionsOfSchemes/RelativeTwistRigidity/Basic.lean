/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeTwistRigidity/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Cover

/-!
# Restriction between affine opens generates homogeneous elements near each point

Let `A` be a quasi-coherent graded `𝒪_S`-algebra and `U ⊆ V` affine opens. Every homogeneous element
of `A(U)` becomes, near each point of `Proj A(U)`, the restriction of an element of `A(V)` after
multiplication by an element of degree zero.

## Main definitions

* `Generates`: near every point of `Proj 𝒜`, each homogeneous element of `𝒜` is, up to an element of
  degree zero, in the image of a homomorphism `ℬ →+*ᵍ 𝒜`.

## Main results

* `generates_res`: for every homogeneous `a` of degree `k` over `U` and every point of `Proj A(U)`
  there are `d` of degree zero and `c` of degree `k` over `V` such that `a` times the restriction of
  `d` is the restriction of `c` and the restriction of `d` does not vanish at the point.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.RelativeTwistRigidity

universe u u' w w'

/-! ### Homogeneous elements in the image up to degree zero -/

section Ring

variable {R : Type u} {σ : Type w} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {R' : Type u'} {σ' : Type w'} [CommRing R'] [SetLike σ' R']
  {ℬ : ℕ → σ'}

/-- For every homogeneous `a` of `𝒜` and every point of `Proj 𝒜` there are `d` of degree zero and
`c` in `ℬ` such that `a * ψ d = ψ c` and `ψ d` does not vanish at the point. -/
def Generates (ψ : ℬ →+*ᵍ 𝒜) : Prop :=
  ∀ (k : ℕ) (a : 𝒜 k) (x : ProjectiveSpectrum 𝒜),
    ∃ (d : ℬ 0) (c : ℬ k), (ψ (d : R') : R) ∉ x.asHomogeneousIdeal ∧
      (a : R) * ψ (d : R') = ψ (c : R')

end Ring

/-! ### Affine opens of the base -/

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U V : S.Opens) (h : U ≤ V)
  (hU : IsAffineOpen U) (hV : IsAffineOpen V)

include hU hV

/-- For every homogeneous `a` of degree `k` over `U` and every point of `Proj A(U)` there are `d` of
degree zero and `c` of degree `k` over `V` such that `a` times the restriction of `d` is the
restriction of `c` and the restriction of `d` does not vanish at the point. -/
theorem generates_res : Generates (A.res h) := by
  intro k a x
  obtain ⟨f, hf, hnv⟩ := exists_basicOpen_strHom_notMem A h hU hV x
  obtain ⟨N, c, hc⟩ := exists_pow_mul_eq_res A h hU hV f hf k a
  refine ⟨⟨A.strHom V (f ^ N), A.strHom_mem V _⟩, c, ?_, ?_⟩
  · rw [res_apply A, A.resRingHom_strHom, map_pow, map_pow]
    exact Submonoid.pow_mem (Ideal.primeCompl x.asHomogeneousIdeal.toIdeal) hnv N
  · rw [res_apply A, A.resRingHom_strHom, map_pow]
    exact hc

end DCAG.AlgebraicGeometry.RelativeTwistRigidity

end
