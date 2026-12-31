/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/TensorBaseChange/RingCriterion.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapConstruction

/-!
# The base-change map of a ring square as a base change of modules

For a square of rings `R → A`, `R → R'`, `A → A'`, `R' → A'`, a complex `K` of `A`-modules and a map
`K ⊗^L_A A' ⟶ K'`, the base change map in degree `n`,

`H^n(K ⊗^L_R R') ⊗_{A ⊗_R R'} A' ⟶ H^n(K')`,

([Stacks, Tag 0DJ7]) is an isomorphism exactly when `H^n(K ⊗^L_R R') ⟶ H^n(K')` exhibits its target
as the base change of its source along `A ⊗_R R' ⟶ A'`.

## Main results

* `RingTheory.TorIndependence.isIso_ringBaseChangeCohomologyMap_iff_isBaseChange`: the base-change
  map in degree `n` is an isomorphism if and only if the comparison map is a base change.

## References

* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

universe u


namespace RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

variable {R A R' A' : Type u}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
  [Algebra R A] [Algebra R R'] [Algebra R A']
  [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']

variable (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
  (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    (algebraMap A A')).functor.obj K ⟶ K') (n : ℤ)

/-- The base-change map sends `a ⊗ m` to `a` times the image of `m` under the comparison map. -/
theorem ringBaseChangeCohomologyMap_tmul (a : A')
    (m : baseChangeCohomologyCat (R := R) (R' := R') K n) :
    (ringBaseChangeCohomologyMap (R := R) (R' := R') K K' φ n).hom
        (a ⊗ₜ[A ⊗[R] R', baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')] m) =
      a • (cohomologyComparisonLinearMap (R := R) (R' := R') K K' φ n).hom m := by
  have h := ModuleCat.ExtendScalars.smul_tmul
    (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')) a (1 : A') m
  rw [mul_one] at h
  exact (congrArg _ h.symm).trans
    (((ringBaseChangeCohomologyMap (R := R) (R' := R') K K' φ n).hom.map_smul a _).trans
      (congrArg (a • ·) (ringBaseChangeCohomologyMap_one_tmul (R := R) (R' := R') K K' φ n m)))

/-- The base-change map `H^n(K ⊗^L_R R') ⊗_{A ⊗_R R'} A' ⟶ H^n(K')` is an isomorphism if and
only if the comparison map `H^n(K ⊗^L_R R') ⟶ H^n(K')` exhibits `H^n(K')` as the base change of
`H^n(K ⊗^L_R R')` along `A ⊗_R R' ⟶ A'`. -/
theorem isIso_ringBaseChangeCohomologyMap_iff_isBaseChange :
    letI := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')).toAlgebra
    letI : IsScalarTower (A ⊗[R] R') A'
        ((ModuleCat.restrictScalars (baseChangeTensorRingMap (R := R) (A := A) (R' := R')
          (A' := A'))).obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K')) :=
      ⟨fun b a x ↦
        mul_smul (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A') b) a x⟩
    IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') K K' φ n) ↔
      IsBaseChange A' (cohomologyComparisonLinearMap (R := R) (R' := R') K K' φ n).hom := by
  let := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')).toAlgebra
  let : IsScalarTower (A ⊗[R] R') A'
      ((ModuleCat.restrictScalars (baseChangeTensorRingMap (R := R) (A := A) (R' := R')
        (A' := A'))).obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K')) :=
    ⟨fun b a x ↦ mul_smul (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A') b) a x⟩
  set b := ringBaseChangeCohomologyMap (R := R) (R' := R') K K' φ n
  have hb := ringBaseChangeCohomologyMap_tmul (R := R) (R' := R') K K' φ n
  refine ⟨fun _ ↦ IsBaseChange.of_equiv (asIso b).toLinearEquiv
    fun m ↦ (hb 1 m).trans (one_smul _ _), fun hbc ↦ ?_⟩
  have hfe : (b.hom : _ → _) = hbc.equiv := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul a m => exact (hb a m).trans (IsBaseChange.equiv_tmul hbc a m).symm
    | add x y hx hy =>
      exact (map_add b.hom x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add hbc.equiv x y).symm)
  exact (ConcreteCategory.isIso_iff_bijective b).2 (hfe ▸ hbc.equiv.bijective)

end RingTheory.TorIndependence
