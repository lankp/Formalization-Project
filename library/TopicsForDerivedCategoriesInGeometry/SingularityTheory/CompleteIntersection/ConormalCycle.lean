/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.HomologicalAlgebra.ShortComplex.ModuleCat
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeTor

/-!
# The conormal cycles of the tensored bar complex

Let `A → R` be a surjection of commutative `k`-algebras with kernel `I`, given as an extension
`P : Algebra.Extension k R`.  In the two-sided bar resolution of `A` tensored with `R ⊗[k] R`
over `A ⊗[k] A`, the element $1 \otimes i \otimes 1$ is a cycle for `i ∈ I`, and for `a : A`
the bar differentials identify the classes of $\bar a \otimes i \otimes 1$,
$1 \otimes a i \otimes 1$ and $1 \otimes i \otimes \bar a$ ([Lan26l, Remark 4.3]).

## Main definitions

* `DCAG.CompleteIntersection.conormalCycle`: the element $1 \otimes a \otimes 1$.
* `DCAG.CompleteIntersection.cotangentToHomology`: the morphism of `R ⊗[k] R`-modules
  from `I / I ^ 2`, with its diagonal structure, to the homology in degree one, sending the class
  of `i` to the class of $1 \otimes i \otimes 1$.

## Main results

* `DCAG.CompleteIntersection.d_conormalCycle_eq_zero`
* `DCAG.CompleteIntersection.d_mk_barTwo_left`,
  `DCAG.CompleteIntersection.d_mk_barTwo_right`: the two boundaries.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- The element $1 \otimes a \otimes 1$ of degree `1` of the tensored bar complex; it is a cycle
when `a` lies in the kernel of `A → R`. -/
def conormalCycle (a : P.Ring) :
    (extendScalars.{u, u, u} (extensionTensorMap P)).obj
      (barResolutionObj (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring)
        (B := P.Ring)).toRingHom (diagonalModule k P.Ring) 2) :=
  ExtendScalars.mk (extensionTensorMap P) 1 (barOne k P.Ring 1 (a ⊗ₜ[k] 1))

/-- The element `conormalCycle P a` is `1` tensored with `barOne k A 1 (a ⊗ 1)`. -/
lemma conormalCycle_eq (a : P.Ring) :
    conormalCycle P a = ExtendScalars.mk (extensionTensorMap P) 1 (barOne k P.Ring 1 (a ⊗ₜ[k] 1)) :=
  rfl

/-- The differential of $1 \otimes a \otimes 1$ is $\bar a \otimes 1 - 1 \otimes \bar a$. -/
lemma d_conormalCycle (a : P.Ring) :
    (extendScalars.{u, u, u} (extensionTensorMap P)).map
        ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
          (A := P.Ring) (B := P.Ring)).toRingHom).barD (diagonalModule k P.Ring) 1)
        (conormalCycle P a) =
      ExtendScalars.mk (extensionTensorMap P)
        (algebraMap P.Ring R a ⊗ₜ[k] 1 - 1 ⊗ₜ[k] algebraMap P.Ring R a) (barZero k P.Ring 1) := by
  have h1 : ExtendScalars.mk (extensionTensorMap P) 1 (barZero k P.Ring (a ⊗ₜ[k] 1)) =
      ExtendScalars.mk (extensionTensorMap P) (algebraMap P.Ring R a ⊗ₜ[k] 1)
        (barZero k P.Ring 1) := by
    rw [mk_barZero_eq]
    simp
  have h2 : ExtendScalars.mk (extensionTensorMap P) 1 (barZero k P.Ring (1 ⊗ₜ[k] a)) =
      ExtendScalars.mk (extensionTensorMap P) (1 ⊗ₜ[k] algebraMap P.Ring R a)
        (barZero k P.Ring 1) := by
    rw [mk_barZero_eq]
    simp
  rw [conormalCycle, ExtendScalars.map_mk, barD_one_barOne, map_sub,
    ExtendScalars.sub_mk, one_mul, one_mul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, h1,
    h2]

/-- For `a` in the kernel of `A → R`, the element $1 \otimes a \otimes 1$ is a cycle. -/
lemma d_conormalCycle_eq_zero (a : P.Ring) (ha : algebraMap P.Ring R a = 0) :
    (extendScalars.{u, u, u} (extensionTensorMap P)).map
        ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
          (A := P.Ring) (B := P.Ring)).toRingHom).barD (diagonalModule k P.Ring) 1)
        (conormalCycle P a) = 0 := by
  have h₀ : algebraMap P.Ring R a ⊗ₜ[k] (1 : R) - 1 ⊗ₜ[k] algebraMap P.Ring R a = 0 := by
    rw [ha, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero]
  exact (d_conormalCycle P a).trans
    ((congrArg (fun w ↦ ExtendScalars.mk (extensionTensorMap P) w (barZero k P.Ring 1)) h₀).trans
      (ExtendScalars.zero_mk _ _))

/-- In the tensored bar complex, a factor `x` of `A ⊗[k] A` in the first entry of the element
`barOne k A x y` of degree one can be moved into the scalar `w` of `R ⊗[k] R`, as its image under
`A ⊗[k] A → R ⊗[k] R`. -/
lemma mk_barOne (w : R ⊗[k] R) (x y : P.Ring ⊗[k] P.Ring) :
    ExtendScalars.mk (extensionTensorMap P) w (barOne k P.Ring x y) =
      ExtendScalars.mk (extensionTensorMap P) (w * extensionTensorMap P x)
        (barOne k P.Ring 1 y) := by
  rw [ExtendScalars.mk_mul_map, smul_barOne, mul_one]

/-- The multiple by `w` in `R ⊗[k] R` of the element `1 ⊗ a ⊗ 1` is the class of `w` tensored with
the element `barOne k A 1 (a ⊗ 1)` of degree one of the bar resolution. -/
lemma smul_conormalCycle (w : R ⊗[k] R) (a : P.Ring) :
    w • conormalCycle P a =
      ExtendScalars.mk (extensionTensorMap P) w (barOne k P.Ring 1 (a ⊗ₜ[k] 1)) :=
  (ExtendScalars.smul_mk _ w 1 _).trans
    (congrArg (fun v ↦ ExtendScalars.mk (extensionTensorMap P) v
      (barOne k P.Ring 1 (a ⊗ₜ[k] 1))) (mul_one w))

/-- The differential of $1 \otimes a \otimes i \otimes 1$ is
$\bar a \otimes i \otimes 1 - 1 \otimes a i \otimes 1 + 1 \otimes a \otimes \bar i$. -/
lemma d_mk_barTwo_left (a i : P.Ring) :
    (extendScalars.{u, u, u} (extensionTensorMap P)).map
        ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
          (A := P.Ring) (B := P.Ring)).toRingHom).barD (diagonalModule k P.Ring) 2)
        (ExtendScalars.mk (extensionTensorMap P) 1
          (barTwo k P.Ring 1 (a ⊗ₜ[k] 1) (i ⊗ₜ[k] 1))) =
      ((algebraMap P.Ring R a ⊗ₜ[k] (1 : R)) • conormalCycle P i - (conormalCycle P (a * i) -
        ExtendScalars.mk (extensionTensorMap P) ((1 : R) ⊗ₜ[k] algebraMap P.Ring R i)
          (barOne k P.Ring 1 (a ⊗ₜ[k] 1))) :
        (extendScalars.{u, u, u} (extensionTensorMap P)).obj
          (barResolutionObj (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring)
            (B := P.Ring)).toRingHom (diagonalModule k P.Ring) 2)) := by
  have h1 : ExtendScalars.mk (extensionTensorMap P) 1
      (barOne k P.Ring (a ⊗ₜ[k] 1) (i ⊗ₜ[k] 1)) =
        (algebraMap P.Ring R a ⊗ₜ[k] (1 : R)) • conormalCycle P i := by
    rw [mk_barOne, smul_conormalCycle]
    simp
  have h3 : ExtendScalars.mk (extensionTensorMap P) 1
      (barOne k P.Ring 1 ((a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] i))) =
        ExtendScalars.mk (extensionTensorMap P) ((1 : R) ⊗ₜ[k] algebraMap P.Ring R i)
          (barOne k P.Ring 1 (a ⊗ₜ[k] 1)) := by
    rw [barOne_mul_includeRight, ← ExtendScalars.mk_mul_map]
    simp
  rw [ExtendScalars.map_mk, barD_two_barTwo, map_sub, map_sub, one_mul,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    h1]
  exact congrArg₂ (· - ·) rfl (congrArg₂ (· - ·) rfl h3)

/-- The differential of $1 \otimes i \otimes a \otimes 1$ is
$\bar i \otimes a \otimes 1 - 1 \otimes i a \otimes 1 + 1 \otimes i \otimes \bar a$. -/
lemma d_mk_barTwo_right (i a : P.Ring) :
    (extendScalars.{u, u, u} (extensionTensorMap P)).map
        ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
          (A := P.Ring) (B := P.Ring)).toRingHom).barD (diagonalModule k P.Ring) 2)
        (ExtendScalars.mk (extensionTensorMap P) 1
          (barTwo k P.Ring 1 (i ⊗ₜ[k] 1) (a ⊗ₜ[k] 1))) =
      (ExtendScalars.mk (extensionTensorMap P) (algebraMap P.Ring R i ⊗ₜ[k] (1 : R))
          (barOne k P.Ring 1 (a ⊗ₜ[k] 1)) - (conormalCycle P (i * a) -
        ((1 : R) ⊗ₜ[k] algebraMap P.Ring R a) • conormalCycle P i) :
        (extendScalars.{u, u, u} (extensionTensorMap P)).obj
          (barResolutionObj (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring)
            (B := P.Ring)).toRingHom (diagonalModule k P.Ring) 2)) := by
  have h1 : ExtendScalars.mk (extensionTensorMap P) 1
      (barOne k P.Ring (i ⊗ₜ[k] 1) (a ⊗ₜ[k] 1)) =
        ExtendScalars.mk (extensionTensorMap P) (algebraMap P.Ring R i ⊗ₜ[k] (1 : R))
          (barOne k P.Ring 1 (a ⊗ₜ[k] 1)) := by
    rw [mk_barOne]
    simp
  have h3 : ExtendScalars.mk (extensionTensorMap P) 1
      (barOne k P.Ring 1 ((i ⊗ₜ[k] 1) * (1 ⊗ₜ[k] a))) =
        ((1 : R) ⊗ₜ[k] algebraMap P.Ring R a) • conormalCycle P i := by
    rw [barOne_mul_includeRight, ← ExtendScalars.mk_mul_map, smul_conormalCycle]
    simp
  rw [ExtendScalars.map_mk, barD_two_barTwo, map_sub, map_sub, one_mul,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    h1]
  exact congrArg₂ (· - ·) rfl (congrArg₂ (· - ·) rfl h3)

/-! ### The classes of the cycles -/

/-- The element `1 ⊗ a ⊗ 1` of the tensored bar complex is additive in `a`. -/
lemma conormalCycle_add (a a' : P.Ring) :
    conormalCycle P (a + a') = conormalCycle P a + conormalCycle P a' := by
  rw [conormalCycle, conormalCycle, conormalCycle, TensorProduct.add_tmul, barOne_add, map_add]

/-- For `i` in the kernel of `A → R`, the cycle $1 \otimes i \otimes 1$ of the tensored bar
complex. -/
def conormalCycleKer (i : P.ker) : LinearMap.ker ((diagonalBaseChangeBarComplex P).d 1 0).hom :=
  ⟨conormalCycle P i, d_conormalCycle_eq_zero P i (RingHom.mem_ker.1 i.2)⟩

/-- The element underlying the cycle `conormalCycleKer P i` is `conormalCycle P i`. -/
@[simp]
lemma coe_conormalCycleKer (i : P.ker) : (conormalCycleKer P i).1 = conormalCycle P i :=
  rfl

/-- For `i` in the kernel of `A → R`, the homology class of the cycle $1 \otimes i \otimes 1$. -/
def conormalHomologyClass (i : P.ker) : (diagonalBaseChangeBarComplex P).homology 1 :=
  (diagonalBaseChangeBarComplex P).moduleCatHomologyClass 2 1 0 (by simp) (by simp)
    (conormalCycleKer P i)

/-- `conormalHomologyClass P i` is the homology class of `conormalCycleKer P i`. -/
lemma conormalHomologyClass_eq (i : P.ker) :
    conormalHomologyClass P i = (diagonalBaseChangeBarComplex P).moduleCatHomologyClass 2 1 0
      (by simp) (by simp) (conormalCycleKer P i) :=
  rfl

/-- The homology class of the cycle `1 ⊗ i ⊗ 1` is additive in the element `i` of the kernel `I`. -/
lemma conormalHomologyClass_add (i i' : P.ker) :
    conormalHomologyClass P (i + i') = conormalHomologyClass P i + conormalHomologyClass P i' :=
  (congrArg _ (Subtype.ext (conormalCycle_add P i i') :
    conormalCycleKer P (i + i') = conormalCycleKer P i + conormalCycleKer P i')).trans
      (map_add _ _ _)

/-- The classes of $1 \otimes a i \otimes 1$ and $\bar a \otimes i \otimes 1$ agree. -/
lemma conormalHomologyClass_smul_left (a : P.Ring) (i : P.ker) :
    conormalHomologyClass P (a • i) =
      (algebraMap P.Ring R a ⊗ₜ[k] (1 : R)) • conormalHomologyClass P i := by
  have hi : algebraMap P.Ring R i = 0 := RingHom.mem_ker.1 i.2
  have h₀ : ExtendScalars.mk (extensionTensorMap P) ((1 : R) ⊗ₜ[k] algebraMap P.Ring R i)
      (barOne k P.Ring 1 (a ⊗ₜ[k] 1)) = 0 := by
    rw [hi, TensorProduct.tmul_zero, ExtendScalars.zero_mk]
  have h : (diagonalBaseChangeBarComplex P).moduleCatHomologyClass 2 1 0 (by simp) (by simp)
      ((algebraMap P.Ring R a ⊗ₜ[k] (1 : R)) • conormalCycleKer P i -
        conormalCycleKer P (a • i)) = 0 :=
    (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _ _ _ _).2
      ⟨ExtendScalars.mk (extensionTensorMap P) 1
        (barTwo k P.Ring 1 (a ⊗ₜ[k] 1) ((i : P.Ring) ⊗ₜ[k] 1)),
        (d_mk_barTwo_left P a i).trans (congrArg₂ (· - ·) rfl
          ((congrArg (fun t ↦ conormalCycle P (a * i) - t) h₀).trans (sub_zero _)))⟩
  rw [map_sub, map_smul, sub_eq_zero] at h
  exact h.symm

/-- The classes of $1 \otimes a i \otimes 1$ and $1 \otimes i \otimes \bar a$ agree. -/
lemma conormalHomologyClass_smul_right (a : P.Ring) (i : P.ker) :
    conormalHomologyClass P (a • i) =
      ((1 : R) ⊗ₜ[k] algebraMap P.Ring R a) • conormalHomologyClass P i := by
  have hi : algebraMap P.Ring R i = 0 := RingHom.mem_ker.1 i.2
  have h₀ : ExtendScalars.mk (extensionTensorMap P) (algebraMap P.Ring R i ⊗ₜ[k] (1 : R))
      (barOne k P.Ring 1 (a ⊗ₜ[k] 1)) = 0 := by
    rw [hi, TensorProduct.zero_tmul, ExtendScalars.zero_mk]
  have h : (diagonalBaseChangeBarComplex P).moduleCatHomologyClass 2 1 0 (by simp) (by simp)
      (((1 : R) ⊗ₜ[k] algebraMap P.Ring R a) • conormalCycleKer P i -
        conormalCycleKer P (a • i)) = 0 :=
    (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _ _ _ _).2
      ⟨ExtendScalars.mk (extensionTensorMap P) 1
        (barTwo k P.Ring 1 ((i : P.Ring) ⊗ₜ[k] 1) (a ⊗ₜ[k] 1)),
        (d_mk_barTwo_right P i a).trans
          ((congrArg (· - (conormalCycle P (i * a) -
            ((1 : R) ⊗ₜ[k] algebraMap P.Ring R a) • conormalCycle P i)) h₀).trans
              ((zero_sub _).trans ((neg_sub _ _).trans
                (congrArg (fun t ↦ ((1 : R) ⊗ₜ[k] algebraMap P.Ring R a) • conormalCycle P i -
                  conormalCycle P t) (mul_comm (i : P.Ring) a)))))⟩
  rw [map_sub, map_smul, sub_eq_zero] at h
  exact h.symm

/-- The class of $1 \otimes i \otimes 1$, as an `A`-linear map from the kernel of `A → R` to
the homology of the tensored bar complex with `A` acting through the first factor. -/
def conormalHomologyClassLinearMap :
    P.ker →ₗ[P.Ring] (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).obj
      ((diagonalBaseChangeBarComplex P).homology 1) where
  toFun := conormalHomologyClass P
  map_add' := conormalHomologyClass_add P
  map_smul' := conormalHomologyClass_smul_left P

/-- The linear map that sends an element `i` of the kernel `I` to the homology class of `1 ⊗ i ⊗ 1`
vanishes on `I ^ 2`. -/
lemma smul_top_le_ker_conormalHomologyClassLinearMap :
    (P.ker • ⊤ : Submodule P.Ring P.ker) ≤ LinearMap.ker (conormalHomologyClassLinearMap P) :=
  Submodule.smul_le.2 fun a ha i _ ↦ LinearMap.mem_ker.2 <|
    (conormalHomologyClass_smul_left P a i).trans
      ((congrArg (· • conormalHomologyClass P i)
        (by rw [RingHom.mem_ker.1 ha, TensorProduct.zero_tmul] :
          algebraMap P.Ring R a ⊗ₜ[k] (1 : R) = 0)).trans (zero_smul _ _))

/-- The map induced on `I / I ^ 2` by the classes of the cycles $1 \otimes i \otimes 1$. -/
def kerCotangentToHomology :
    P.ker.Cotangent →ₗ[P.Ring] (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).obj
      ((diagonalBaseChangeBarComplex P).homology 1) :=
  (P.ker • ⊤ : Submodule P.Ring P.ker).liftQ (conormalHomologyClassLinearMap P)
    (smul_top_le_ker_conormalHomologyClassLinearMap P)

/-- The map from `I / I ^ 2` to the homology of the tensored bar complex sends the class of `i` to
the homology class of `1 ⊗ i ⊗ 1`. -/
lemma kerCotangentToHomology_toCotangent (i : P.ker) :
    kerCotangentToHomology P (Ideal.toCotangent _ i) = conormalHomologyClass P i :=
  rfl

/-- The class of $1 \otimes i \otimes 1$ as a function of the class of `i` in the cotangent
module `I / I ^ 2`. -/
def cotangentToHomologyFun (c : P.Cotangent) : (diagonalBaseChangeBarComplex P).homology 1 :=
  kerCotangentToHomology P c.val

/-- The function `cotangentToHomologyFun P` on the cotangent module of the presentation sends the
class of `i` to the homology class of `1 ⊗ i ⊗ 1`. -/
lemma cotangentToHomologyFun_mk (i : P.ker) :
    cotangentToHomologyFun P (Algebra.Extension.Cotangent.mk i) = conormalHomologyClass P i :=
  rfl

/-- The function `cotangentToHomologyFun P` from the cotangent module of the presentation to the
homology of the tensored bar complex is additive. -/
lemma cotangentToHomologyFun_add (c c' : P.Cotangent) :
    cotangentToHomologyFun P (c + c') =
      cotangentToHomologyFun P c + cotangentToHomologyFun P c' :=
  map_add (kerCotangentToHomology P) c.val c'.val

/-- The two `R`-actions on the classes of the cycles $1 \otimes i \otimes 1$ agree with the
`R`-module structure of `I / I ^ 2`. -/
lemma cotangentToHomologyFun_smul (w : R ⊗[k] R) (c : P.Cotangent) :
    cotangentToHomologyFun P (Algebra.TensorProduct.lmul' k (S := R) w • c) =
      w • cotangentToHomologyFun P c := by
  obtain ⟨i, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
  induction w using TensorProduct.inductionOn with
  | tmul r s =>
    obtain ⟨a, rfl⟩ := P.algebraMap_surjective r
    obtain ⟨b, rfl⟩ := P.algebraMap_surjective s
    have h : (Algebra.TensorProduct.lmul' k (S := R)
        (algebraMap P.Ring R a ⊗ₜ[k] algebraMap P.Ring R b)) •
          Algebra.Extension.Cotangent.mk i = Algebra.Extension.Cotangent.mk (a • b • i) := by
      rw [Algebra.TensorProduct.lmul'_apply_tmul, ← map_mul, algebraMap_smul, ← map_smul,
        mul_smul]
    calc cotangentToHomologyFun P ((Algebra.TensorProduct.lmul' k (S := R)
          (algebraMap P.Ring R a ⊗ₜ[k] algebraMap P.Ring R b)) •
            Algebra.Extension.Cotangent.mk i)
        = conormalHomologyClass P (a • b • i) := congrArg (cotangentToHomologyFun P) h
      _ = (algebraMap P.Ring R a ⊗ₜ[k] (1 : R)) • conormalHomologyClass P (b • i) :=
        conormalHomologyClass_smul_left P a (b • i)
      _ = (algebraMap P.Ring R a ⊗ₜ[k] (1 : R)) •
            (((1 : R) ⊗ₜ[k] algebraMap P.Ring R b) • conormalHomologyClass P i) :=
        congrArg _ (conormalHomologyClass_smul_right P b i)
      _ = (algebraMap P.Ring R a ⊗ₜ[k] algebraMap P.Ring R b) • conormalHomologyClass P i := by
        rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add w w' hw hw' =>
    exact (congrArg (cotangentToHomologyFun P) (by rw [map_add, add_smul])).trans
      ((cotangentToHomologyFun_add P _ _).trans
        ((congrArg₂ (· + ·) hw hw').trans (add_smul _ _ _).symm))

/-- The morphism of `R ⊗[k] R`-modules from `I / I ^ 2`, with its diagonal bimodule structure,
to the homology in degree one of the tensored bar complex, sending the class of `i` to the
class of the cycle $1 \otimes i \otimes 1$. -/
def cotangentToHomology :
    (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
        (ModuleCat.of R P.Cotangent) ⟶ (diagonalBaseChangeBarComplex P).homology 1 :=
  ModuleCat.ofHom
    (X := (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
      (ModuleCat.of R P.Cotangent))
    { toFun := cotangentToHomologyFun P
      map_add' := cotangentToHomologyFun_add P
      map_smul' := cotangentToHomologyFun_smul P }

/-- The morphism of `R ⊗[k] R`-modules from `I / I ^ 2` to the homology of the tensored bar complex
sends the class of `i` to the homology class of `1 ⊗ i ⊗ 1`. -/
lemma cotangentToHomology_mk (i : P.ker) :
    cotangentToHomology P (Algebra.Extension.Cotangent.mk i) = conormalHomologyClass P i :=
  rfl

end DCAG.CompleteIntersection
