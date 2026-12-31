/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistPowers/DerivedTwistDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.DerivedQCohDetection
public import SchemeTheory.CohomologyOfSchemes.ProjTwistPowers.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# The twists of `Proj 𝒜` detect the zero object of `D_QCoh(𝒪_X)`

Let `X = Proj 𝒜` for a graded ring `𝒜` generated in degree one, with `𝒪_X(1)` ample.  An object `K`
of `D_QCoh(𝒪_X)` is zero if every morphism `𝒪_X(-p)[-j] ⟶ K` with `p ≥ 0` is zero.  This is
[Stacks, Tag 0BQR] for `𝒪_X(1)`.  It applies to `X = P^n_A`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistPowers.isZero_of_forall_hom_twistingSheaf_neg_eq_zero`: the
  statement for `Proj 𝒜`.
* `DCAG.ProjectiveSpace.isZero_of_forall_hom_twistingSheaf_neg_eq_zero`: the statement for `P^n_A`.

## References

* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
-/

-- The locally small model of `D(𝒪_X)`, which is not a global instance.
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

/-- If all morphisms `Y ⟶ K` are zero and `X ≅ Y`, then all morphisms `X ⟶ K` are zero. -/
private theorem eq_zero_of_iso_of_forall_eq_zero {C : Type*} [Category C] [Preadditive C]
    {X Y K : C}
    (e : X ≅ Y) (h : ∀ ψ : Y ⟶ K, ψ = 0) (φ : X ⟶ K) : φ = 0 :=
  (cancel_epi e.inv).1 (by rw [h (e.inv ≫ φ), comp_zero])

/-- **The twists `𝒪_X(-p)`, `p ≥ 0`, detect the zero object of `D_QCoh(𝒪_X)` on `X = Proj 𝒜`**, for
`𝒜` generated in degree one with `𝒪_X(1)` ample.  See also [Stacks, Tag 0BQR]. -/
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
    (X := AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1) hL K hKQ (fun p j φ ↦ ?_)
  exact eq_zero_of_iso_of_forall_eq_zero ((DerivedCategory.singleFunctor
    (AlgebraicGeometry.Proj 𝒜).Modules j).mapIso
      (tensorPowModuleIsoTwistingSheaf 𝒜 hgen (-(p : ℤ)))) (hvan p j) φ

end DCAG.AlgebraicGeometry.ProjTwistPowers

namespace DCAG.ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial

/-- The degree-one part of `A[T₀, …, Tₙ]` generates it over the degree-zero part. -/
private theorem adjoin_coe_degree_one_homogeneousSubmodule (A : Type u) [CommRing A] (n : ℕ) :
    Algebra.adjoin (homogeneousSubmodule (Fin (n + 1)) A 0)
      ((homogeneousSubmodule (Fin (n + 1)) A 1 : Set (MvPolynomial (Fin (n + 1)) A))) = ⊤ := by
  rw [← DCAG.AlgebraicGeometry.ProjTwistMono.range_coe_degree_one
    (homogeneousSubmodule (Fin (n + 1)) A)]
  exact DCAG.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
    (Fin (n + 1)) A

/-- **The twists `𝒪(-p)`, `p ≥ 0`, detect the zero object of `D_QCoh(𝒪_X)` on
`X = P^n_A = Proj A[T₀, …, Tₙ]`**: an object `K` with quasi-coherent cohomology sheaves is zero if
every morphism `𝒪(-p)[-j] ⟶ K` is zero. See also [Stacks, Tag 0BQR]. -/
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
    (adjoin_coe_degree_one_homogeneousSubmodule A n)
    (isAmple_twistingSheaf_one A n) K hKQ hvan

end DCAG.ProjectiveSpace

end
