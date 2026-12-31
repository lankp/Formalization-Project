/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjChain/PolynomialSurjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# `Proj` of a ring generated in degree one is a closed subscheme of projective space

Let `S` be a graded ring generated as an algebra over a ring `R` by elements `x_0, …, x_n` of degree
one. The homomorphism `R[T_0, …, T_n] → S`, `T_i ↦ x_i`, is surjective in every degree and induces a
closed immersion `Proj S ⟶ ℙⁿ_R`.

## Main definitions

* `polyGradedHom`: the homomorphism of graded rings `R[T_0, …, T_n] → S` which sends `T_i` to `x_i`.
* `projToProjectiveSpace`: the morphism `Proj S ⟶ ℙⁿ_R` induced by `T_i ↦ x_i`.

## Main results

* `aeval_mem_of_mem_homogeneousSubmodule`: the value of a homogeneous polynomial of degree `d` at
  elements of degree one has degree `d`.
* `surjective_gradedAddHom_polyGradedHom`: if the `x_i` generate `S` as an `R`-algebra, the
  homomorphism is surjective in every degree.
* `isClosedImmersion_projToProjectiveSpace`: if the `x_i` generate `S` as an `R`-algebra, the
  morphism `Proj S ⟶ ℙⁿ_R` is a closed immersion.

## References

* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01ND](https://stacks.math.columbia.edu/tag/01ND)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

universe u w

namespace DCAG.AlgebraicGeometry.RelativeProjChain

attribute [local instance] MvPolynomial.gradedAlgebra

section Base

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra R S]
  {τ : Type w} [SetLike τ S] [AddSubgroupClass τ S] (𝒮 : ℕ → τ) [GradedRing 𝒮]
  (halg : ∀ r : R, algebraMap R S r ∈ 𝒮 0) {n : ℕ} (x : Fin (n + 1) → S)
  (hx : ∀ i, x i ∈ 𝒮 1)

include halg hx

/-- The value of a homogeneous polynomial of degree `d` at elements of degree one has degree `d`. -/
theorem aeval_mem_of_mem_homogeneousSubmodule {d : ℕ} {p : MvPolynomial (Fin (n + 1)) R}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) :
    MvPolynomial.aeval x p ∈ 𝒮 d := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun e he ↦ ?_
  have hdeg : ∑ j ∈ e.support, e j • (1 : ℕ) = d := by
    have h := hp (MvPolynomial.mem_support_iff.mp he)
    rwa [Finsupp.weight_apply] at h
  have hprod : ∏ j ∈ e.support, x j ^ e j ∈ 𝒮 d := by
    have h := SetLike.prod_pow_mem_graded 𝒮 (fun _ : Fin (n + 1) ↦ (1 : ℕ)) x
      (F := e.support) e fun k _ ↦ hx k
    rwa [hdeg] at h
  have h := SetLike.mul_mem_graded (halg (p.coeff e)) hprod
  simpa using h

/-- The homomorphism of graded rings `R[T_0, …, T_n] → S` which sends `T_i` to `x_i`. -/
def polyGradedHom : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ 𝒮 where
  toRingHom := (MvPolynomial.aeval x).toRingHom
  map_mem := aeval_mem_of_mem_homogeneousSubmodule 𝒮 halg x hx

/-- If the `x_i` generate `S` as an `R`-algebra, the homomorphism is surjective in every degree. -/
theorem surjective_gradedAddHom_polyGradedHom (hgen : Algebra.adjoin R (Set.range x) = ⊤)
    (d : ℕ) :
    Function.Surjective ((polyGradedHom 𝒮 halg x hx).gradedAddHom d) := by
  rintro ⟨s, hs⟩
  obtain ⟨p, hp⟩ : s ∈ (MvPolynomial.aeval (R := R) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, hgen]
    exact Algebra.mem_top
  refine ⟨DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) p d,
    Subtype.ext ?_⟩
  have h := congrArg (fun z ↦ (z d : S)) (DirectSum.decompose_map (ℬ := 𝒮)
    (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (polyGradedHom 𝒮 halg x hx) (x := p))
  have hs' : polyGradedHom 𝒮 halg x hx p = s := hp
  simp only [hs', DirectSum.decompose_of_mem_same 𝒮 hs, DirectSum.map_apply] at h
  exact h.symm

/-- If the `x_i` generate `S` as an `R`-algebra, the homomorphism is surjective in all large
degrees. -/
theorem eventually_surjective_polyGradedHom (hgen : Algebra.adjoin R (Set.range x) = ⊤) :
    ∀ᶠ d : ℕ in atTop,
      Function.Surjective (GradedRingHom.gradedAddHom (polyGradedHom 𝒮 halg x hx) d) :=
  Filter.Eventually.of_forall (surjective_gradedAddHom_polyGradedHom 𝒮 halg x hx hgen)

/-- The morphism `Proj S ⟶ ℙⁿ_R` induced by `T_i ↦ x_i`. -/
def projToProjectiveSpace (hgen : Algebra.adjoin R (Set.range x) = ⊤) :
    AlgebraicGeometry.Proj 𝒮 ⟶
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  (Scheme.topIso (AlgebraicGeometry.Proj 𝒮)).inv ≫
    ((AlgebraicGeometry.Proj 𝒮).isoOfEq
      (mapDomain_eq_top_of_eventually_surjective _ 𝒮 (polyGradedHom 𝒮 halg x hx)
        (eventually_surjective_polyGradedHom 𝒮 halg x hx hgen))).inv ≫
    mapHom _ 𝒮 (polyGradedHom 𝒮 halg x hx)

/-- If the `x_i` generate `S` as an `R`-algebra, the morphism `Proj S ⟶ ℙⁿ_R` is a closed immersion.
-/
@[ega "II 2.9.2" "(i), special case", ega "II 2.9.5" "finite free M"]
theorem isClosedImmersion_projToProjectiveSpace (hgen : Algebra.adjoin R (Set.range x) = ⊤) :
    IsClosedImmersion (projToProjectiveSpace 𝒮 halg x hx hgen) := by
  have h := isClosedImmersion_mapHom_of_eventually_surjective
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 𝒮 (polyGradedHom 𝒮 halg x hx)
    (eventually_surjective_polyGradedHom 𝒮 halg x hx hgen)
  rw [projToProjectiveSpace]
  infer_instance

end Base

end DCAG.AlgebraicGeometry.RelativeProjChain

end
