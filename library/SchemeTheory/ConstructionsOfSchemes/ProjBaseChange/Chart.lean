/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjBaseChange/Chart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.MapDomain

/-!
# The standard chart of `Proj R[T]` is the base change of the standard chart of the integral model

The standard chart `R[T]_{(Tᵢ)}` and that of the integral model form a pushout square of commutative
rings.

## Main results

* `DCAG.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map`: The polynomial ring over `R`
  is the base change along `R₀ → R` of the polynomial ring over `R₀`.
* `DCAG.AlgebraicGeometry.ProjBaseChange.isPushout_chartBaseChange`: The standard chart of `Proj
  R[T]` at `Tᵢ` is the base change along `R₀ → R` of that of `Proj R₀[T]`.

## References

* [Stacks Project, Tag 01M3](https://stacks.math.columbia.edu/tag/01M3)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjPolyChart

namespace DCAG.AlgebraicGeometry.ProjBaseChange

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The polynomial ring over `R` is the base change along `R₀ → R` of the polynomial ring over `R₀`.
-/
theorem isPushout_mvPolynomial_map {R₀ R : Type u} [CommRing R₀] [CommRing R]
    (κ : R₀ →+* R) (Y : Type) :
    IsPushout (CommRingCat.ofHom κ)
      (CommRingCat.ofHom (MvPolynomial.C : R₀ →+* MvPolynomial Y R₀))
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial Y R))
      (CommRingCat.ofHom (MvPolynomial.map κ)) := by
  let _ := κ.toAlgebra
  refine (CommRingCat.isPushout_tensorProduct R₀ R (MvPolynomial Y R₀)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (MvPolynomial.algebraTensorAlgEquiv R₀ R).toRingEquiv.toCommRingCatIso rfl ?_ ?_ ?_
  · refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    simp
  · refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    simp [RingEquiv.toCommRingCatIso, Algebra.TensorProduct.includeLeftRingHom,
      MvPolynomial.smul_eq_C_mul]
  · refine CommRingCat.hom_ext (RingHom.ext fun p ↦ ?_)
    simp [RingEquiv.toCommRingCatIso, RingHom.algebraMap_toAlgebra]

/-- The standard chart of `Proj R[T]` at `Tᵢ` is the base change along `R₀ → R` of that of `Proj
R₀[T]`. -/
theorem isPushout_chartBaseChange {R₀ R : Type u} [CommRing R₀] [CommRing R]
    (κ : R₀ →+* R) (n : ℕ) (i : Fin (n + 1)) :
    IsPushout (CommRingCat.ofHom κ) (CommRingCat.ofHom (coeffToAway R₀ n i))
      (CommRingCat.ofHom (coeffToAway R n i))
      (CommRingCat.ofHom (chartBaseChange R₀ n κ i)) :=
  (isPushout_mvPolynomial_map κ {j : Fin (n + 1) // j ≠ i}).of_iso
    (Iso.refl _) (Iso.refl _) (chartEquiv R₀ n i).toCommRingCatIso
    (chartEquiv R n i).toCommRingCatIso rfl
    (CommRingCat.hom_ext (RingHom.ext fun r ↦ by
      simp [RingEquiv.toCommRingCatIso]))
    (CommRingCat.hom_ext (RingHom.ext fun r ↦ by
      simp [RingEquiv.toCommRingCatIso]))
    (CommRingCat.hom_ext (RingHom.ext fun p ↦ by
      simpa [RingEquiv.toCommRingCatIso] using (chartBaseChange_chartHom R₀ n κ i p).symm))

end DCAG.AlgebraicGeometry.ProjBaseChange
