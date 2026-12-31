/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RetractBaseChange
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorAssoc
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorComplex

/-!
# The base change of the diagonal bimodule to the triple tensor product

Let `R` and `C` be commutative algebras over a commutative ring `k`.  The ring `R ⊗[k] C` is the
pushout of the multiplication `R ⊗[k] R → R` and of `R ⊗[k] R → R ⊗[k] R ⊗[k] C`,
`r ⊗ s ↦ r ⊗ s ⊗ 1`.  Hence the diagonal bimodule `R` becomes `R ⊗[k] C` after this extension of
scalars.

## Main definitions

* `DCAG.CompleteIntersection.tripleMul`: the multiplication of the first two factors.
* `DCAG.CompleteIntersection.extendDiagonalComplexIso`: the isomorphism, for complexes.

## Main results

* `DCAG.CompleteIntersection.isPushout_tripleMul`: the pushout.
* `DCAG.CompleteIntersection.extendDiagonalComplexIso_hom_f_one`: the isomorphism sends
  `1 ⊗ 1` to `1`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat CochainComplex.ExtendScalars

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

variable (k R C : Type u) [CommRing k] [CommRing R] [CommRing C] [Algebra k R] [Algebra k C]

set_option quotPrecheck false in
/-- The first inclusion `X → X ⊗[k] Y`. -/
local notation "inl" X:arg Y:arg =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `Y → X ⊗[k] Y`. -/
local notation "inr" X:arg Y:arg =>
  (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)).toRingHom

set_option quotPrecheck false in
/-- The multiplication `R ⊗[k] R → R`. -/
local notation "μ" => (Algebra.TensorProduct.lmul' k (S := R)).toRingHom

/-! ### The multiplication of the first two factors -/

/-- The homomorphism `R ⊗[k] R ⊗[k] C → R ⊗[k] C`, `r ⊗ s ⊗ c ↦ r s ⊗ c`. -/
def tripleMul : R ⊗[k] (R ⊗[k] C) →ₐ[k] R ⊗[k] C :=
  Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft (AlgHom.id k _)

/-- The homomorphism `x ↦ 1 ⊗ x` from `R ⊗[k] C` to `R ⊗[k] R ⊗[k] C`, followed by the
multiplication of the first two factors, is the identity. -/
lemma tripleMul_comp_tripleRight :
    (tripleMul k R C).toRingHom.comp (tripleRight k R R C).toRingHom = RingHom.id _ :=
  congrArg AlgHom.toRingHom ((congrArg (tripleMul k R C).comp
    (tripleRight_eq_includeRight k R R C)).trans (Algebra.TensorProduct.productMap_right _ _))

/-- The homomorphism `r ⊗ c ↦ r ⊗ 1 ⊗ c` from `R ⊗[k] C` to `R ⊗[k] R ⊗[k] C`, followed by the
multiplication of the first two factors, is the identity. -/
lemma tripleMul_comp_tripleOuter :
    (tripleMul k R C).toRingHom.comp (tripleOuter k R R C).toRingHom = RingHom.id _ :=
  congrArg AlgHom.toRingHom (show (tripleMul k R C).comp (tripleOuter k R R C) =
    AlgHom.id k _ from by
    ext <;> simp [tripleMul])

/-- The square of the multiplications `R ⊗[k] R → R` and `R ⊗[k] R ⊗[k] C → R ⊗[k] C` is a
pushout. -/
lemma isPushout_tripleMul :
    IsPushout (CommRingCat.ofHom μ) (CommRingCat.ofHom (tripleLeft k R R C).toRingHom)
      (CommRingCat.ofHom (inl R C)) (CommRingCat.ofHom (tripleMul k R C).toRingHom) := by
  have h₁ : CommRingCat.ofHom (inr R R) ≫ CommRingCat.ofHom μ = 𝟙 _ :=
    CommRingCat.hom_ext (lmul'_comp_includeRight k R)
  have h₂ : CommRingCat.ofHom (tripleRight k R R C).toRingHom ≫
      CommRingCat.ofHom (tripleMul k R C).toRingHom = 𝟙 _ :=
    CommRingCat.hom_ext (tripleMul_comp_tripleRight k R C)
  refine IsPushout.of_left (h₁₁ := CommRingCat.ofHom (inr R R)) (v₁₁ := CommRingCat.ofHom (inl R C))
    (h₂₁ := CommRingCat.ofHom (tripleRight k R R C).toRingHom) ?_ ?_
      (isPushout_tripleTensor k R R C).flip
  · rw [h₁, h₂]
    exact IsPushout.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
  · refine CommRingCat.hom_ext (congrArg AlgHom.toRingHom (show
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := C)).comp
        (Algebra.TensorProduct.lmul' k (S := R)) =
          (tripleMul k R C).comp (tripleLeft k R R C) from ?_))
    ext <;> simp [tripleMul]

/-! ### The base change of the diagonal bimodule -/

/-- The extension of scalars of the complex `R[0]` of bimodules along `r ⊗ s ↦ r ⊗ s ⊗ 1` is
`(R ⊗[k] C)[0]`, as a complex of modules over `R ⊗[k] R ⊗[k] C` through the multiplication of the
first two factors. -/
def extendDiagonalComplexIso :
    (mapCochainComplex (tripleLeft k R R C).toRingHom).obj (diagonalComplex k R) ≅
      retractComplex (tripleMul k R C).toRingHom :=
  extendRetractComplexIso (isPushout_tripleMul k R C)

/-- The element `1 ⊗ 1` of the base change of the diagonal bimodule, in degree `0`. -/
def extendDiagonalOne :
    ((mapCochainComplex (tripleLeft k R R C).toRingHom).obj (diagonalComplex k R)).X 0 :=
  ExtendScalars.mk (tripleLeft k R R C).toRingHom 1
    (show (diagonalComplex k R).X 0 from singleMk ((diagonalModuleEquiv k R).symm 1))

/-- The element `extendDiagonalOne` is `1 ⊗ 1`. -/
lemma extendDiagonalOne_eq : extendDiagonalOne k R C =
    ExtendScalars.mk (tripleLeft k R R C).toRingHom 1
      (show (diagonalComplex k R).X 0 from singleMk ((diagonalModuleEquiv k R).symm 1)) :=
  rfl

/-- The isomorphism `extendDiagonalComplexIso` sends `1 ⊗ 1` to `1`. -/
lemma extendDiagonalComplexIso_hom_f_one :
    (extendDiagonalComplexIso k R C).hom.f 0 (extendDiagonalOne k R C) =
      singleMk (show R ⊗[k] C from 1) :=
  (extendRetractComplexIso_hom_f_mk (isPushout_tripleMul k R C) 1).trans
    (congrArg (singleMk (ρ := (ModuleCat.restrictScalars.{u, u, u}
      (tripleMul k R C).toRingHom).obj (ModuleCat.of (R ⊗[k] C) (R ⊗[k] C)))) (map_one (inl R C)))

end DCAG.CompleteIntersection
