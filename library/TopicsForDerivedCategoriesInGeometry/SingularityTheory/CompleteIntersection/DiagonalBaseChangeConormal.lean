/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalHomologySequence

/-!
# The conormal module as the cohomology in degree minus one

Let `A → R` be a surjection of commutative `k`-algebras with kernel `I`, given as an extension
`P : Algebra.Extension k R`, with `A` and `R` projective over `k`.  This file proves that
$H^{-1}(\mathcal T_{R/A}) \cong I / I^2$ as `R ⊗[k] R`-modules, with the diagonal bimodule
structure on `I / I ^ 2` ([Lan26l, Remark 4.3]): the morphism `[i] ↦ [1 ⊗ i ⊗ 1]` of
`DCAG.CompleteIntersection.cotangentToHomology` is an isomorphism, because the
identification $H_1 \cong \operatorname{Tor}^A_1(R, R) \cong I \otimes_A R \cong I / I^2$ sends
the class of the cycle $1 \otimes i \otimes 1$ to the class of `i`.

## Main definitions

* `DCAG.CompleteIntersection.diagonalBaseChangeHomologyNegOneIso`: the isomorphism
  $H^{-1}(\mathcal T_{R/A}) \cong I / I^2$ of `R ⊗[k] R`-modules.

## Main results

* `DCAG.CompleteIntersection.instIsIsoCotangentToHomology`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)
  [Module.Projective k P.Ring] [Module.Projective k R]

/-- The comparison of complexes sends $1 \otimes (1 \otimes i \otimes 1)$ to the cycle
$1 \otimes i \otimes 1$. -/
lemma tensorBarComplexIso_hom_f_tensorExtensionBarOne (i : P.ker) :
    (tensorBarComplexIso P).hom.f 1 (tensorExtensionBarOne P i) = conormalCycle P i :=
  extendScalarsTensorLeftIso_hom_app_one_tmul P _ _

/-- The cycle $1 \otimes i \otimes 1$ in the tensored bar complex seen as a complex of
`A`-modules. -/
def conormalCycleKerRestrict (i : P.ker) :
    LinearMap.ker ((((restrictScalars.{u, u, u}
      (algebraMap P.Ring (R ⊗[k] R))).mapHomologicalComplex _).obj
        (diagonalBaseChangeBarComplex P)).d 1 0).hom :=
  ⟨(conormalCycleKer P i).1, (conormalCycleKer P i).2⟩

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The element of the tensored bar complex underlying the cycle `conormalCycleKerRestrict P i` is
$1 \otimes i \otimes 1$. -/
@[simp]
lemma coe_conormalCycleKerRestrict (i : P.ker) :
    (conormalCycleKerRestrict P i).1 = conormalCycle P i :=
  rfl

/-- The comparison of complexes sends the class of $1 \otimes (1 \otimes i \otimes 1)$ to the
class of $1 \otimes i \otimes 1$. -/
lemma homologyMap_tensorBarComplexIso_class (i : P.ker) :
    HomologicalComplex.homologyMap (tensorBarComplexIso P).hom 1
        ((kerTensorBarShortComplex P).X₃.moduleCatHomologyClass 2 1 0 (by simp) (by simp)
          ⟨tensorExtensionBarOne P i, d_tensorExtensionBarOne P i⟩) =
      HomologicalComplex.moduleCatHomologyClass _ 2 1 0 (by simp) (by simp)
        (conormalCycleKerRestrict P i) :=
  (HomologicalComplex.homologyMap_moduleCatHomologyClass 2 1 0 (by simp) (by simp)
    (tensorBarComplexIso P).hom _ (by
      rw [tensorBarComplexIso_hom_f_tensorExtensionBarOne, ← coe_conormalCycleKer]
      exact (conormalCycleKer P i).2)).trans
    (congrArg _ (Subtype.ext ((tensorBarComplexIso_hom_f_tensorExtensionBarOne P i).trans
      (coe_conormalCycleKer P i).symm)))

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The differential of the tensored bar complex seen as a complex of `A`-modules. -/
lemma restrictScalars_diagonalBaseChangeBarComplex_d_apply (i j : ℕ)
    (y : (diagonalBaseChangeBarComplex P).X i) :
    (((restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).mapHomologicalComplex _).obj
      (diagonalBaseChangeBarComplex P)).d i j y = (diagonalBaseChangeBarComplex P).d i j y :=
  rfl

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- A cycle of the tensored bar complex is a boundary if and only if it is one in the complex
seen as a complex of `A`-modules. -/
lemma moduleCatHomologyClass_eq_zero_iff_restrictScalars
    (x : LinearMap.ker ((diagonalBaseChangeBarComplex P).d 1 0).hom) :
    (diagonalBaseChangeBarComplex P).moduleCatHomologyClass 2 1 0 (by simp) (by simp) x = 0 ↔
      (((restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).mapHomologicalComplex
        _).obj (diagonalBaseChangeBarComplex P)).moduleCatHomologyClass 2 1 0 (by simp) (by simp)
          ⟨x.1, x.2⟩ = 0 := by
  rw [HomologicalComplex.moduleCatHomologyClass_eq_zero_iff,
    HomologicalComplex.moduleCatHomologyClass_eq_zero_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, (restrictScalars_diagonalBaseChangeBarComplex_d_apply P 2 1 y).trans hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, (restrictScalars_diagonalBaseChangeBarComplex_d_apply P 2 1 y).symm.trans hy⟩⟩

/-- The map from `I / I ^ 2` to the homology in degree one of the tensored bar complex is
injective. -/
theorem cotangentToHomology_injective : Function.Injective (cotangentToHomology P) := by
  refine (injective_iff_map_eq_zero (cotangentToHomology P).hom).2 fun c hc ↦ ?_
  obtain ⟨i, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
  have h1 := (moduleCatHomologyClass_eq_zero_iff_restrictScalars P (conormalCycleKer P i)).1
    ((conormalHomologyClass_eq P i).symm.trans ((cotangentToHomology_mk P i).symm.trans hc))
  have h2 : (kerTensorBarShortComplex P).X₃.moduleCatHomologyClass 2 1 0 (by simp) (by simp)
      ⟨tensorExtensionBarOne P i, d_tensorExtensionBarOne P i⟩ = 0 :=
    (ConcreteCategory.isIso_iff_bijective
      (HomologicalComplex.homologyMap (tensorBarComplexIso P).hom 1)).1 inferInstance |>.1
        (((homologyMap_tensorBarComplexIso_class P i).trans h1).trans (map_zero _).symm)
  exact (homologyOneToCotangent_class P i).symm.trans
    ((congrArg (homologyOneToCotangent P) h2).trans (map_zero _))

/-- The map from `I / I ^ 2` to the homology in degree one of the tensored bar complex is
surjective. -/
theorem cotangentToHomology_surjective : Function.Surjective (cotangentToHomology P) := by
  intro h
  obtain ⟨z, rfl⟩ := (diagonalBaseChangeBarComplex P).moduleCatHomologyClass_surjective 2 1 0
    (by simp) (by simp) h
  obtain ⟨d', hd'⟩ := ((ConcreteCategory.isIso_iff_bijective
    (HomologicalComplex.homologyMap (tensorBarComplexIso P).hom 1)).1 inferInstance).2
      ((((restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).mapHomologicalComplex
        _).obj (diagonalBaseChangeBarComplex P)).moduleCatHomologyClass 2 1 0 (by simp) (by simp)
          ⟨z.1, z.2⟩)
  obtain ⟨i, hi⟩ := Algebra.Extension.Cotangent.mk_surjective (homologyOneToCotangent P d')
  have h3 := (homologyOneToCotangent_bijective P).1 ((homologyOneToCotangent_class P i).trans hi)
  have h4 := (homologyMap_tensorBarComplexIso_class P i).symm.trans
    ((congrArg (HomologicalComplex.homologyMap (tensorBarComplexIso P).hom 1) h3).trans hd')
  have h5 : (((restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).mapHomologicalComplex
      _).obj (diagonalBaseChangeBarComplex P)).moduleCatHomologyClass 2 1 0 (by simp) (by simp)
        ⟨(conormalCycleKer P i - z).1, (conormalCycleKer P i - z).2⟩ = 0 :=
    (map_sub _ (conormalCycleKerRestrict P i) ⟨z.1, z.2⟩).trans (sub_eq_zero.2 h4)
  have h6 := (moduleCatHomologyClass_eq_zero_iff_restrictScalars P (conormalCycleKer P i - z)).2 h5
  rw [map_sub, sub_eq_zero, ← conormalHomologyClass_eq] at h6
  exact ⟨Algebra.Extension.Cotangent.mk i, (cotangentToHomology_mk P i).trans h6⟩

/-- The morphism of `R ⊗[k] R`-modules from `I / I ^ 2` to the homology in degree one of the
tensored bar complex is an isomorphism. -/
instance instIsIsoCotangentToHomology : IsIso (cotangentToHomology P) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨cotangentToHomology_injective P, cotangentToHomology_surjective P⟩

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- **Remark 4.3** (`rmk:bar_notation`), degree minus one: for a surjection `A → R` of
`k`-algebras with kernel `I`, there is an isomorphism $H^{-1}(\mathcal T_{R/A}) \cong I / I^2$
of `R ⊗[k] R`-modules, where `I / I ^ 2` has its diagonal bimodule structure.

Source statement: "In degree minus one, tensoring the exact sequence $0\to I\to A\to R\to 0$
with $R$ over $A$ yields
$0\to\operatorname{Tor}^A_1(R,R)\to I\otimes_A R\to R\to R\otimes_A R\to0$.
The morphism $I\otimes_A R\to R$ is zero. Indeed, its image is the image of $I$ in $R$, and so
this yields
$H^{-1}(\mathcal{T}_{R/A})\cong\operatorname{Tor}^A_1(R,R)\cong I\otimes_A R\cong I/I^2$.
[…] We check that they are identifications of $R\otimes_k R$-modules, with the diagonal action
on $I/I^2$. Indeed, under the bar complex description, the class of $i\in I$ is represented by
the cycle $1\otimes i\otimes1$. […] Hence, the two $R$-actions on
$H^{-1}(\mathcal{T}_{R/A})$ agree, and in fact coincide with the natural $R$-module structure
on $I/I^2$."

Here `k` is a commutative ring and `A` and `R` are projective over `k`, which holds for `k` a
field.  The inverse sends the class of `i` to the class of the cycle $1 \otimes i \otimes 1$
of the two-sided bar resolution of `A` tensored with `R ⊗[k] R`
(`diagonalBaseChangeHomologyNegOneIso_inv`, `cotangentToHomologyFun_mk`).  The proof uses
Mathlib's homology sequence (`CategoryTheory.ShortComplex.ShortExact.δ`) for the sequence
$0\to I\to A\to R\to0$ tensored with the bar resolution of `R`. -/
@[paper Lan26l "rmk:bar_notation" "(degree minus one)"]
def diagonalBaseChangeHomologyNegOneIso :
    (DerivedCategory.homologyFunctor _ (-1)).obj (diagonalBaseChange P) ≅
      (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
        (ModuleCat.of R P.Cotangent) :=
  diagonalBaseChangeHomologyIsoBarComplex P 1 ≪≫ (asIso (cotangentToHomology P)).symm

/-- The inverse of `diagonalBaseChangeHomologyNegOneIso` is the map `[i] ↦ [1 ⊗ i ⊗ 1]` followed
by the identification of the homology of the tensored bar complex with the cohomology of
$\mathcal T_{R/A}$. -/
lemma diagonalBaseChangeHomologyNegOneIso_inv :
    (diagonalBaseChangeHomologyNegOneIso P).inv =
      cotangentToHomology P ≫ (diagonalBaseChangeHomologyIsoBarComplex P 1).inv :=
  rfl

/-- For a presentation `A → R` with `A` and `R` projective over `k`, the isomorphism from `H⁻¹` of
`R ⊗ᴸ_A R` to `I / I ^ 2`, followed by the map that sends the class of `i` to the homology class of
`1 ⊗ i ⊗ 1`, is the identification of this cohomology with the homology of the tensored bar complex
in degree one. -/
@[reassoc (attr := simp)]
lemma diagonalBaseChangeHomologyNegOneIso_hom_comp_cotangentToHomology :
    (diagonalBaseChangeHomologyNegOneIso P).hom ≫ cotangentToHomology P =
      (diagonalBaseChangeHomologyIsoBarComplex P 1).hom :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (IsIso.inv_hom_id (cotangentToHomology P))).trans (Category.comp_id _))

end DCAG.CompleteIntersection
