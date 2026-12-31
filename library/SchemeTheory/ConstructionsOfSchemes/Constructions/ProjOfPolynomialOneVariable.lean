/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjOfPolynomialOneVariable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.AffineIntoProjective
public import SchemeTheory.LimitsOfSchemes.ChowLemma
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom

/-!
# `Proj` of a polynomial ring in one variable

Let `A` be a commutative ring and let `S = A[T]`, graded by total degree. The canonical morphism
`Proj S → Spec S₀` is an isomorphism, since the standard open `D₊(T)` is all of `Proj S`.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpace.oneVariableFromZeroEquiv`: The part of degree zero of `A[T]` is
  the part of degree zero of its localization at `T`.
* `AlgebraicGeometry.ProjectiveSpace.oneVariableProjIsoSpec`: `Proj A[T] ≅ Spec A`: the canonical
  isomorphism `Proj A[T] ≅ Spec A[T]₀` followed by `Spec` of the identification of the ring of
  constants `A[T]₀` with `A`.

## Main results

* `AlgebraicGeometry.ProjectiveSpace.oneVariable_basicOpen_X_zero_eq_top`: The standard open `D₊(T)`
  is all of `Proj A[T]`.
* `AlgebraicGeometry.ProjectiveSpace.coe_oneVariableFromZeroEquiv`: The identification
  `oneVariableFromZeroEquiv` of degree-zero rings is the canonical map `a ↦ a / 1`.
* `AlgebraicGeometry.ProjectiveSpace.isIso_toSpecZero_oneVariable`: The canonical morphism `Proj
  A[T] ⟶ Spec A[T]₀` is an isomorphism.

## References

* [Stacks Project, Tag 01MI](https://stacks.math.columbia.edu/tag/01MI)
* [Stacks Project, Tag 01ME](https://stacks.math.columbia.edu/tag/01ME)
-/

@[expose] public section

open CategoryTheory HomogeneousLocalization MvPolynomial

namespace AlgebraicGeometry.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (A : Type u) [CommRing A]

/-- The standard open `D₊(T)` is all of `Proj A[T]`. -/
theorem oneVariable_basicOpen_X_zero_eq_top :
    Proj.basicOpen (homogeneousSubmodule (Fin 1) A) (X 0) = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top' (𝒜 := homogeneousSubmodule (Fin 1) A)
    (X : Fin 1 → MvPolynomial (Fin 1) A)
    (fun i ↦ ⟨1, X_mem_homogeneousSubmodule 0 _ i⟩)
    (adjoin_range_X_homogeneousSubmodule_zero 0 _)
  exact (iSup_unique fun i : Fin 1 ↦
    Proj.basicOpen (homogeneousSubmodule (Fin 1) A) (X i)).symm.trans h

/-- The standard chart `Spec (A[T]_T)₀ ⟶ Proj A[T]` at `T` is an isomorphism. -/
instance isIso_awayι_oneVariable :
    IsIso (Proj.awayι (homogeneousSubmodule (Fin 1) A) (X 0)
      (X_mem_homogeneousSubmodule 0 A 0) Nat.one_pos) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [Proj.opensRange_awayι, oneVariable_basicOpen_X_zero_eq_top]

/-- The part of degree zero of `A[T]` is the part of degree zero of its localization at `T`. -/
noncomputable def oneVariableFromZeroEquiv :
    ↥(homogeneousSubmodule (Fin 1) A 0) ≃+* Away (homogeneousSubmodule (Fin 1) A) (X 0) :=
  ((gradeZeroEquiv (Fin 1) A).symm.trans (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm).trans
    (awayChartEquiv 0 A)

/-- The identification `oneVariableFromZeroEquiv` of degree-zero rings is the canonical map
`a ↦ a / 1`. -/
theorem coe_oneVariableFromZeroEquiv : ⇑(oneVariableFromZeroEquiv A) =
    fromZeroRingHom (homogeneousSubmodule (Fin 1) A) (Submonoid.powers (X 0)) := by
  funext b
  change awayChartInv 0 A (C ((gradeZeroEquiv (Fin 1) A).symm b)) = _
  rw [awayChartInv, eval₂Hom_C]
  change fromZeroRingHom _ _ ((algebraMap A _) _) = _
  congr 1
  exact (gradeZeroEquiv (Fin 1) A).apply_symm_apply b

/-- The canonical map from the degree-zero part of `A[T]` to the degree-zero part of the
localization away from `T` is an isomorphism of rings. -/
instance isIso_ofHom_fromZeroRingHom_oneVariable : IsIso (CommRingCat.ofHom
    (fromZeroRingHom (homogeneousSubmodule (Fin 1) A) (Submonoid.powers (X 0)))) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (by
    simpa only [CommRingCat.hom_ofHom, ← coe_oneVariableFromZeroEquiv A] using
      (oneVariableFromZeroEquiv A).bijective)

/-- The canonical morphism `Proj A[T] ⟶ Spec A[T]₀` is an isomorphism. -/
@[stacks 01MI]
theorem isIso_toSpecZero_oneVariable :
    IsIso (Proj.toSpecZero (homogeneousSubmodule (Fin 1) A)) := by
  have h : Proj.toSpecZero (homogeneousSubmodule (Fin 1) A) =
      CategoryTheory.inv (Proj.awayι (homogeneousSubmodule (Fin 1) A) (X 0)
        (X_mem_homogeneousSubmodule 0 A 0) Nat.one_pos) ≫
      Spec.map (CommRingCat.ofHom
        (fromZeroRingHom (homogeneousSubmodule (Fin 1) A) (Submonoid.powers (X 0)))) := by
    rw [← Proj.awayι_toSpecZero (homogeneousSubmodule (Fin 1) A) (X 0)
      (X_mem_homogeneousSubmodule 0 A 0) Nat.one_pos, IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- `Proj A[T] ≅ Spec A`: the canonical isomorphism `Proj A[T] ≅ Spec A[T]₀` followed by `Spec` of
the identification of the ring of constants `A[T]₀` with `A`. -/
noncomputable def oneVariableProjIsoSpec :
    Proj (homogeneousSubmodule (Fin 1) A) ≅ Spec (.of A) :=
  have := isIso_toSpecZero_oneVariable A
  asIso (Proj.toSpecZero (homogeneousSubmodule (Fin 1) A) ≫
    Spec.map (gradeZeroEquiv (Fin 1) A).toCommRingCatIso.hom)

end AlgebraicGeometry.ProjectiveSpace
