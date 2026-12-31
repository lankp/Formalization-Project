/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TopDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.TwistWeights
public import SchemeTheory.CohomologyOfSchemes.TopCech

/-!
# The dual of the top Čech cohomology of a twisting sheaf

Let `R` be a ring.  The part of degree `d` of `(T₀ ⋯ Tₙ)⁻¹ R[T₀⁻¹, …, Tₙ⁻¹]` and that of degree `-n
- 1 - d` of `R[T₀, …, Tₙ]` are dual by the coefficient of `(T₀ ⋯ Tₙ)⁻¹` in the product.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.twistChartBasis`,
  `DCAG.ProjectiveSpace.Cohomology.negativeTwistPartBasis`: the bases of monomials.
* `DCAG.ProjectiveSpace.Cohomology.topDualEquiv`: the isomorphism with the dual.
* `DCAG.ProjectiveSpace.Cohomology.topCechCohomologyDualEquiv`: the isomorphism of the cokernel of
  `topCechDiff` with the dual of the part of degree `-n - 1 - d` of `R[T₀, …, Tₙ]`.

## References

* [Stacks Project, Tag 01XU](https://stacks.math.columbia.edu/tag/01XU)
-/

@[expose] public noncomputable section

open Finsupp

universe u

namespace DCAG.ProjectiveSpace.Cohomology

variable {R : Type u} [CommRing R] {n : ℕ} {d : ℤ}

/-! ### Finiteness of a polynomial chart -/

/-- There are finitely many monomials of degree `d` in the chart with no variable inverted. -/
theorem finite_laurentMonomials_empty (n : ℕ) (d : ℤ) :
    (laurentMonomials n d (∅ : Set (Fin (n + 1)))).Finite :=
  (DCAG.ProjectiveCohomology.finite_nonneg_weights d).subset fun _ he =>
    ⟨he.1, fun i => he.2 i (by simp)⟩

/-- The type of Laurent monomials of degree `d` in the chart with no variable inverted is finite. -/
instance instFiniteLaurentMonomialsEmpty (n : ℕ) (d : ℤ) :
    Finite (laurentMonomials n d (∅ : Set (Fin (n + 1)))) :=
  (finite_laurentMonomials_empty n d).to_subtype

/-! ### The monomial bases -/

/-- The Laurent monomial basis of the degree-`d` part of `R[T₀, …, Tₙ, 1/∏_{i ∈ S} Tᵢ]`. -/
def twistChartBasis (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (S : Set (Fin (n + 1))) :
    Module.Basis (laurentMonomials n d S) R (twistChart R n d S) :=
  Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp _).symm

/-- The Laurent monomial basis of the degree-`d` part of `(1/(T₀ ⋯ Tₙ)) R[1/T₀, …, 1/Tₙ]`. -/
def negativeTwistPartBasis (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    Module.Basis (negativeLaurentMonomials n d) R (negativeTwistPart R n d) :=
  Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp _).symm

/-! ### The duality -/

open Classical in
/-- The isomorphism of the part of degree `d` of `(T₀ ⋯ Tₙ)⁻¹ R[T₀⁻¹, …, Tₙ⁻¹]` with the dual of the
part of degree `-n - 1 - d` of `R[T₀, …, Tₙ]`. -/
def topDualEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    negativeTwistPart R n d ≃ₗ[R]
      (twistChart R n (-d - ((n : ℤ) + 1)) (∅ : Set (Fin (n + 1))) →ₗ[R] R) :=
  (negativeTwistPartBasis R n d).repr.trans
    ((Finsupp.domLCongr (negativeLaurentMonomialsEquiv n d)).trans
      (twistChartBasis R n (-d - ((n : ℤ) + 1)) (∅ : Set (Fin (n + 1)))).dualBasis.repr.symm)

/-! ### The top Čech cohomology of the standard cover, in the dual form -/

/-- The isomorphism of the cokernel of `topCechDiff` with the dual of the part of degree `-n - 1 -
d` of `R[T₀, …, Tₙ]`. -/
def topCechCohomologyDualEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    (↥(twistChart R n d (Set.univ : Set (Fin (n + 1)))) ⧸
        (LinearMap.range (topCechDiff R n d)).comap
          (twistChart R n d (Set.univ : Set (Fin (n + 1)))).subtype) ≃ₗ[R]
      (twistChart R n (-d - ((n : ℤ) + 1)) (∅ : Set (Fin (n + 1))) →ₗ[R] R) :=
  (topCechCohomologyEquiv R n d).trans (topDualEquiv R n d)

end DCAG.ProjectiveSpace.Cohomology

end
