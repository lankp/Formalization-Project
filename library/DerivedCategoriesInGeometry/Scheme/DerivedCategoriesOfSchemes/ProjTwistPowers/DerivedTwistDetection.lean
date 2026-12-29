/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistPowers/DerivedTwistDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjTwistPowers.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.DerivedTwistDetection
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.DerivedQCohDetection
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# The twists of `Proj 𝒜` detect the zero object of `D_QCoh(𝒪_X)`

`DCAG.AmpleNonvanishingChart.isZero_of_forall_hom_tensorPowModule_neg_eq_zero` detects the
zero object of `D_QCoh(𝒪_X)`, on a scheme with affine diagonal, by the negative tensor powers
`L ^⊗ (-p)` of an ample invertible module, and
`DCAG.AmpleNonvanishingChart.isZero_of_isGE_of_forall_hom_tensorPowModule_neg_eq_zero` does
so on the bounded-below objects of any scheme. On `X = Proj 𝒜` for a graded ring generated in
degree one those powers are the Serre twists `𝒪_X(-p)` of [Stacks, Tag 01MN], by
`DCAG.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf`, and this file
restates the detection in terms of the twists themselves — the vocabulary in which
[Stacks, Tag 0A9V] is stated.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistPowers.isZero_of_forall_hom_twistingSheaf_neg_eq_zero` and
  its bounded-below variant
  `DCAG.AlgebraicGeometry.ProjTwistPowers.isZero_of_isGE_of_forall_hom_twistingSheaf_neg_eq_zero`
  — the detection statement in terms of `𝒪_X(-p)`, for any graded ring whose `𝒪(1)` is ample,
  invertible, and whose degree-one part generates.
* `DCAG.ProjectiveSpace.isZero_of_forall_hom_twistingSheaf_neg_eq_zero` and
  `DCAG.ProjectiveSpace.isZero_of_isGE_of_forall_hom_twistingSheaf_neg_eq_zero` — the same on
  `X = P^n_A = Proj A[T₀, …, Tₙ]`, where all three of those inputs are discharged: ampleness by
  `DCAG.ProjectiveSpace.isAmple_twistingSheaf_one` ([Stacks, Tag 01Q2] at degree one),
  invertibility by [Stacks, Tag 01MW], and degree-one generation by the variables. This is
  [Stacks, Tag 0BQR] for `𝒪(1)`, the input of the last step of [Stacks, Tag 0A9V].

## References

* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
* [Stacks Project, Tag 0A9V](https://stacks.math.columbia.edu/tag/0A9V)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category TopologicalSpace Opposite
open MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.Ample

universe w u

namespace DCAG.AlgebraicGeometry.ProjTwistPowers

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable [DCAG.Ample.IsInvertibleModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1)]

/-- Vanishing of all maps out of `Y` to `K` transfers along an isomorphism `X ≅ Y`. -/
private theorem eq_zero_of_iso_of_forall_eq_zero {C : Type*} [Category C] [Preadditive C]
    {X Y K : C}
    (e : X ≅ Y) (h : ∀ ψ : Y ⟶ K, ψ = 0) (φ : X ⟶ K) : φ = 0 :=
  (cancel_epi e.inv).1 (by rw [h (e.inv ≫ φ), comp_zero])

/-- **The twists `𝒪_X(-p)`, `p ≥ 0`, detect the zero object of `D_QCoh(𝒪_X)` on `X = Proj 𝒜`.**

Here `𝒜` is generated in degree one (`hgen`) and `𝒪_X(1)` is ample (`hL`). This is
`DCAG.AmpleNonvanishingChart.isZero_of_forall_hom_tensorPowModule_neg_eq_zero` at
`L = 𝒪_X(1)` — `Proj 𝒜` is separated, so its diagonal is affine — with the hypothesis
transported along `DCAG.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf`. -/
theorem isZero_of_forall_hom_twistingSheaf_neg_eq_zero
    (hgen : Algebra.adjoin (𝒜 0) ((𝒜 1 : Set S)) = ⊤)
    (hL : IsAmple (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1))
    (K : DerivedCategory (AlgebraicGeometry.Proj 𝒜).Modules)
    (hKQ : ∀ m : ℤ, ((DerivedCategory.homologyFunctor
      (AlgebraicGeometry.Proj 𝒜).Modules m).obj K).IsQuasicoherent)
    (hvan : ∀ (p : ℕ) (j : ℤ) (φ : (DerivedCategory.singleFunctor
      (AlgebraicGeometry.Proj 𝒜).Modules j).obj (twistingSheaf 𝒜 (-(p : ℤ))) ⟶ K), φ = 0) :
    IsZero K := by
  refine DCAG.AmpleNonvanishingChart.isZero_of_forall_hom_tensorPowModule_neg_eq_zero
    (X := AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1) hL K hKQ (fun p j φ => ?_)
  exact eq_zero_of_iso_of_forall_eq_zero ((DerivedCategory.singleFunctor
    (AlgebraicGeometry.Proj 𝒜).Modules j).mapIso
      (tensorPowModuleIsoTwistingSheaf 𝒜 hgen (-(p : ℤ)))) (hvan p j) φ

end DCAG.AlgebraicGeometry.ProjTwistPowers

namespace DCAG.ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial

/-- The degree-one part of `A[T₀, …, Tₙ]` generates it over the degree-zero part. -/
private theorem adjoin_degree_one_homogeneousSubmodule' (A : Type u) [CommRing A] (n : ℕ) :
    Algebra.adjoin (homogeneousSubmodule (Fin (n + 1)) A 0)
      ((homogeneousSubmodule (Fin (n + 1)) A 1 : Set (MvPolynomial (Fin (n + 1)) A))) = ⊤ := by
  rw [← DCAG.AlgebraicGeometry.ProjTwistMono.range_coe_degree_one
    (homogeneousSubmodule (Fin (n + 1)) A)]
  exact DCAG.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
    (Fin (n + 1)) A

/-- **The twists `𝒪(-p)`, `p ≥ 0`, detect the zero object of `D_QCoh(𝒪_X)` on
`X = P^n_A = Proj A[T₀, …, Tₙ]`**: an object `K` with quasi-coherent cohomology sheaves such
that every morphism `𝒪(-p)[-j] ⟶ K` vanishes is zero. This is [Stacks, Tag 0BQR] for the ample
invertible sheaf `𝒪(1)` of [Stacks, Tag 01Q2], in the form the proof of [Stacks, Tag 0A9V]
uses it: `Hom(𝒪(-p)[-j], K) = Hʲ(X, K ⊗^𝐋 𝒪(p))`. -/
theorem isZero_of_forall_hom_twistingSheaf_neg_eq_zero (A : Type u) [CommRing A] (n : ℕ)
    (K : DerivedCategory
      (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (n + 1)) A)).Modules)
    (hKQ : ∀ m : ℤ, ((DerivedCategory.homologyFunctor
      (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (n + 1)) A)).Modules m).obj
        K).IsQuasicoherent)
    (hvan : ∀ (p : ℕ) (j : ℤ) (φ : (DerivedCategory.singleFunctor
      (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (n + 1)) A)).Modules j).obj
        (twistingSheaf (homogeneousSubmodule (Fin (n + 1)) A) (-(p : ℤ))) ⟶ K), φ = 0) :
    IsZero K :=
  DCAG.AlgebraicGeometry.ProjTwistPowers.isZero_of_forall_hom_twistingSheaf_neg_eq_zero
    (homogeneousSubmodule (Fin (n + 1)) A)
    (adjoin_degree_one_homogeneousSubmodule' A n)
    (isAmple_twistingSheaf_one A n) K hKQ hvan

end DCAG.ProjectiveSpace

end
