/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChangeProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import SchemeTheory.AlgebraicCurves.InseparableGenusChangeExample
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Graded homomorphisms of polynomial rings over the coefficient ring

A graded homomorphism `R[S₀, …, Sₘ] ⟶ R[T₀, …, Tₙ]` that fixes the constants induces, on its domain
of definition in `ℙⁿ_R`, a morphism to `ℙᵐ_R` over `Spec R`.

## Main results

* `DCAG.Curves.InseparableGenus.mapHom_comp_projToSpecCoeff`: the statement above.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open DCAG.AlgebraicGeometry.ProjShared (mapDomain)
open DCAG.AlgebraicGeometry.ProjTwistChain (mapHom mapAwayHom mapDomain_hom_ext mem_of_mem
  homOfLE_mapHom_assoc)

universe u

namespace DCAG.Curves.InseparableGenus

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The coefficient ring inside a chart of `Proj` of a polynomial ring -/

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The homomorphism from `R` to the degree-zero part of the localization of `R[T₀, …, Tₙ]` at
`f`. -/
private def coeffToAwayElem (f : MvPolynomial (Fin (n + 1)) R) :
    R →+* Away (polyGrading R n) f :=
  (algebraMap (polyGrading R n 0) (Away (polyGrading R n) f)).comp
    (algebraMap R (polyGrading R n 0))

/-- The homomorphism `coeffToAwayElem` maps `r` to the fraction `r / f ^ 0`. -/
private theorem coeffToAwayElem_apply {d : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    (hf : f ∈ polyGrading R n d) (r : R) :
    coeffToAwayElem R n f r =
      Away.mk (polyGrading R n) hf 0 (MvPolynomial.C r) (by simp) := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]
  exact congrArg (Localization.mk _) (Subtype.ext (pow_zero f).symm)

/-- On the standard open of a homogeneous element `f` of positive degree, the structure morphism of
`Proj R[T₀, …, Tₙ]` is induced by the homomorphism `coeffToAwayElem`. -/
private theorem awayι_comp_projToSpecCoeff_elem {d : ℕ} (hd : 0 < d)
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f ∈ polyGrading R n d) :
    AlgebraicGeometry.Proj.awayι (polyGrading R n) f hf hd ≫ projToSpecCoeff R n =
      Spec.map (CommRingCat.ofHom (coeffToAwayElem R n f)) := by
  have hz : (GradedRing.projZeroRingHom' (polyGrading R n)).comp
      (algebraMap R (MvPolynomial (Fin (n + 1)) R)) = algebraMap R (polyGrading R n 0) := by
    ext r : 1
    have h := GradedRing.projZeroRingHom'_apply_coe (polyGrading R n)
      (algebraMap R (polyGrading R n 0) r)
    rwa [SetLike.GradeZero.coe_algebraMap] at h
  rw [projToSpecCoeff, hz, ← Category.assoc, AlgebraicGeometry.Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) rfl

/-! ### A graded homomorphism fixing the constants is a morphism over the coefficient ring -/

variable {R n}

/-- A graded homomorphism of polynomial rings that fixes the constants commutes with the
homomorphisms `coeffToAwayElem`. -/
private theorem map_coeffToAwayElem {m n : ℕ} (ψ : polyGrading R m →+*ᵍ polyGrading R n)
    (hψ : ∀ r : R, ψ (MvPolynomial.C r) = MvPolynomial.C r) {d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) R} (hf : f ∈ polyGrading R m d) :
    (Away.map ψ f).comp (coeffToAwayElem R m f) = coeffToAwayElem R n (ψ f) := by
  refine RingHom.ext fun r ↦ ?_
  rw [RingHom.comp_apply, coeffToAwayElem_apply R m hf, Away.map_mk,
    HomogeneousLocalization.ext_iff_val, Away.val_mk,
    coeffToAwayElem_apply R n (mem_of_mem _ _ ψ hf), Away.val_mk, hψ]

/-- A graded homomorphism of polynomial rings that fixes the constants induces a morphism over the
coefficient ring from its domain of definition. -/
@[ega "II 2.8.5" "special case"]
theorem mapHom_comp_projToSpecCoeff {m n : ℕ} (ψ : polyGrading R m →+*ᵍ polyGrading R n)
    (hψ : ∀ r : R, ψ (MvPolynomial.C r) = MvPolynomial.C r) :
    mapHom (polyGrading R m) (polyGrading R n) ψ ≫ projToSpecCoeff R m =
      (mapDomain (polyGrading R m) (polyGrading R n) ψ).ι ≫ projToSpecCoeff R n := by
  refine mapDomain_hom_ext _ _ ψ _ _ fun d hd f hf ↦ ?_
  have hψf : (ψ f : MvPolynomial (Fin (n + 1)) R) ∈ polyGrading R n d := ψ.map_mem hf
  have hι : (AlgebraicGeometry.Proj.basicOpen (polyGrading R n) (ψ f)).ι =
      AlgebraicGeometry.Proj.basicOpenToSpec (polyGrading R n) (ψ f) ≫
        AlgebraicGeometry.Proj.awayι (polyGrading R n) (ψ f) hψf hd := by
    rw [AlgebraicGeometry.Proj.awayι,
      ← AlgebraicGeometry.Proj.basicOpenIsoSpec_hom (polyGrading R n) (ψ f) hψf hd,
      Iso.hom_inv_id_assoc]
  have hma : mapAwayHom (polyGrading R m) (polyGrading R n) ψ hd hf =
      AlgebraicGeometry.Proj.basicOpenToSpec (polyGrading R n) (ψ f) ≫
        Spec.map (CommRingCat.ofHom (Away.map ψ f)) ≫
          AlgebraicGeometry.Proj.awayι (polyGrading R m) f hf hd := rfl
  rw [homOfLE_mapHom_assoc (polyGrading R m) (polyGrading R n) ψ hd hf,
    Scheme.homOfLE_ι_assoc, hι, Category.assoc,
    awayι_comp_projToSpecCoeff_elem R n hd hψf, hma, Category.assoc, Category.assoc,
    awayι_comp_projToSpecCoeff_elem R m hd hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    map_coeffToAwayElem ψ hψ hf]

end DCAG.Curves.InseparableGenus

end
