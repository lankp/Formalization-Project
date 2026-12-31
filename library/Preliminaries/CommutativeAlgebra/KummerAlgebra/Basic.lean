/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.CommutativeAlgebra.KummerAlgebra.Defs
import SchemeTheory.EtaleCohomology.KummerTheory.RootExtraction

/-!
# Kummer algebras: universal property, basis and base change

## Main definitions

* `KummerAlgebra.lift`: the universal property.
* `KummerAlgebra.optionEquiv`: the roots can be adjoined one after the other.

## Main results

* `KummerAlgebra.free_and_finite`: the algebra is finite and free over the base.
* `KummerAlgebra.etale`: it is étale if `w` and the $a_i$ are units.
* `KummerAlgebra.splitEquiv`: a part of the roots can be adjoined first.
* `KummerAlgebra.isLocalization_map`: localization of the base localizes the algebra.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.20 (1).
-/

@[expose] public noncomputable section

open TensorProduct

namespace KummerAlgebra

variable {B ι : Type*} [CommRing B] (a : ι → B) (w : ℕ)

/-! ### The universal property -/

/-- The root $t_i$ satisfies $t_i^w=a_i$. -/
@[simp]
theorem root_pow (i : ι) : root a w i ^ w = algebraMap B _ (a i) := by
  rw [← sub_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)

variable {a w}

/-- An algebra homomorphism from $B[t_i]/(t_i^w - a_i)$ is given by roots of order `w` of the
$a_i$. -/
def lift {S : Type*} [CommRing S] [Algebra B S] (s : ι → S)
    (hs : ∀ i, s i ^ w = algebraMap B S (a i)) : KummerAlgebra a w →ₐ[B] S :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval s) fun x hx ↦ by
    have h : Ideal.span (Set.range fun i ↦ MvPolynomial.X i ^ w - MvPolynomial.C (a i)) ≤
        RingHom.ker (MvPolynomial.aeval s : MvPolynomial ι B →ₐ[B] S) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, hs]
    exact h hx

/-- `lift s` sends $t_i$ to $s_i$. -/
@[simp]
theorem lift_root {S : Type*} [CommRing S] [Algebra B S] (s : ι → S)
    (hs : ∀ i, s i ^ w = algebraMap B S (a i)) (i : ι) : lift s hs (root a w i) = s i :=
  MvPolynomial.aeval_X s i

/-- An algebra homomorphism from $B[t_i]/(t_i^w - a_i)$ is determined by the images of the $t_i$. -/
@[ext]
theorem algHom_ext {S : Type*} [CommRing S] [Algebra B S] {f g : KummerAlgebra a w →ₐ[B] S}
    (h : ∀ i, f (root a w i) = g (root a w i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

/-- An induction principle for the elements: constants, sums, and products with a root. -/
theorem induction_on {P : KummerAlgebra a w → Prop} (x : KummerAlgebra a w)
    (h1 : ∀ b, P (algebraMap B _ b)) (h2 : ∀ x y, P x → P y → P (x + y))
    (h3 : ∀ x i, P x → P (x * root a w i)) : P x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction x using MvPolynomial.induction_on with
  | C b => exact h1 b
  | add p q hp hq => exact h2 _ _ hp hq
  | mul_X p i hp => exact h3 _ i hp

/-! ### The basis -/

/-- The homomorphism which adjoins one more root. -/
def ofSome (a : Option ι → B) (w : ℕ) : KummerAlgebra (a ∘ some) w →ₐ[B] KummerAlgebra a w :=
  lift (fun i ↦ root a w (some i)) fun i ↦ root_pow a w (some i)

/-- The roots can be adjoined one after the other. -/
def optionEquiv (a : Option ι → B) (w : ℕ) :
    KummerAlgebra a w ≃ₐ[B] AdjoinRoot
      (Polynomial.X ^ w - Polynomial.C (algebraMap B (KummerAlgebra (a ∘ some) w) (a none))) :=
  AlgEquiv.ofAlgHom
    (lift (fun i ↦ i.elim (AdjoinRoot.root _) fun i ↦ AdjoinRoot.of _ (root (a ∘ some) w i)) (by
      rintro (_ | i)
      · have h := AdjoinRoot.eval₂_root (Polynomial.X ^ w -
          Polynomial.C (algebraMap B (KummerAlgebra (a ∘ some) w) (a none)))
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
          sub_eq_zero] at h
        exact h
      · simp only [Option.elim_some, ← map_pow, root_pow]
        rfl))
    (AdjoinRoot.liftAlgHom _ (ofSome a w) (root a w none) (by
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow]))
    (by
      ext <;> simp [ofSome])
    (by
      ext i
      rcases i with _ | i <;> simp [ofSome])

/-- Families which differ by a bijection of the index sets. -/
def congrEquiv {κ : Type*} (e : κ ≃ ι) (a : ι → B) (w : ℕ) :
    KummerAlgebra (a ∘ e) w ≃ₐ[B] KummerAlgebra a w :=
  AlgEquiv.ofAlgHom (lift (fun k ↦ root a w (e k)) fun k ↦ root_pow a w (e k))
    (lift (fun i ↦ root (a ∘ e) w (e.symm i)) fun i ↦ by simp) (by ext i; simp) (by ext i; simp)

/-- The algebra of the empty family. -/
def isEmptyEquiv [IsEmpty ι] (a : ι → B) (w : ℕ) : B ≃ₐ[B] KummerAlgebra a w :=
  AlgEquiv.ofAlgHom (Algebra.ofId _ _) (lift isEmptyElim isEmptyElim)
    (by ext i; exact isEmptyElim i) (by ext)

variable (a w)

/-- **Lemma 9.20 (1)** (`lem:vanishing-kummer`), the module structure.

Source statement: "The ring $B_3$ is finite and free over $B_1$". -/
@[paper Lan26m "lem:vanishing-kummer" "(1, finite and free)"]
theorem free_and_finite [Finite ι] [NeZero w] :
    Module.Free B (KummerAlgebra a w) ∧ Module.Finite B (KummerAlgebra a w) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨h1, h2⟩ := ih (a ∘ e)
    exact ⟨.of_equiv (congrEquiv e a w).toLinearEquiv, .equiv (congrEquiv e a w).toLinearEquiv⟩
  | h_empty =>
    exact ⟨.of_equiv (isEmptyEquiv a w).toLinearEquiv, .equiv (isEmptyEquiv a w).toLinearEquiv⟩
  | h_option ih =>
    obtain ⟨h1, h2⟩ := ih (a ∘ some)
    have hm := Polynomial.monic_X_pow_sub_C
      (algebraMap B (KummerAlgebra (a ∘ some) w) (a none)) (NeZero.ne w)
    have := hm.free_adjoinRoot
    have := hm.finite_adjoinRoot
    have := Module.Free.trans (R := B) (S := KummerAlgebra (a ∘ some) w) (M := AdjoinRoot
      (Polynomial.X ^ w - Polynomial.C (algebraMap B (KummerAlgebra (a ∘ some) w) (a none))))
    have := Module.Finite.trans (R := B) (KummerAlgebra (a ∘ some) w) (AdjoinRoot
      (Polynomial.X ^ w - Polynomial.C (algebraMap B (KummerAlgebra (a ∘ some) w) (a none))))
    exact ⟨.of_equiv (optionEquiv a w).symm.toLinearEquiv,
      .equiv (optionEquiv a w).symm.toLinearEquiv⟩

/-! ### Ramification -/

/-- **Lemma 9.20 (1) (a)** (`lem:vanishing-kummer`).

Source statement: "the element $s_j$ vanishes at $u^\prime$ if, and only if, $z_j$ vanishes at
$y^\prime$". -/
@[paper Lan26m "lem:vanishing-kummer" "(1, (a))"]
theorem root_mem_iff [NeZero w] (q : Ideal (KummerAlgebra a w)) [q.IsPrime] (i : ι) :
    root a w i ∈ q ↔ a i ∈ q.comap (algebraMap B _) := by
  rw [Ideal.mem_comap, ← root_pow, Ideal.IsPrime.pow_mem_iff_mem ‹_› w (NeZero.pos w)]

/-- If `w` and the $a_i$ are units, the algebra is étale. -/
theorem etale [Finite ι] [NeZero w] (hw : IsUnit (w : B)) (ha : ∀ i, IsUnit (a i)) :
    Algebra.Etale B (KummerAlgebra a w) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have := ih (a ∘ e) fun k ↦ ha (e k)
    exact .of_equiv (congrEquiv e a w)
  | h_empty => exact .of_equiv (isEmptyEquiv a w)
  | h_option ih =>
    have := ih (a ∘ some) fun i ↦ ha (some i)
    have h := (ha none).map (algebraMap B (KummerAlgebra (a ∘ some) w))
    have : Algebra.Etale (KummerAlgebra (a ∘ some) w) (AdjoinRoot (Polynomial.X ^ w -
        Polynomial.C (algebraMap B (KummerAlgebra (a ∘ some) w) (a none)))) :=
      DCAG.Kummer.etale_adjoinRoot_unit
      (by simpa using hw.map (algebraMap B (KummerAlgebra (a ∘ some) w))) (NeZero.ne w) h.unit
    have : Algebra.Etale B (AdjoinRoot (Polynomial.X ^ w -
        Polynomial.C (algebraMap B (KummerAlgebra (a ∘ some) w) (a none)))) :=
      .comp B (KummerAlgebra (a ∘ some) w) _
    exact .of_equiv (optionEquiv a w).symm

/-! ### Adjoining some of the roots first -/

section Split

variable (P : ι → Prop)

/-- The homomorphism from the algebra of a part of the family. -/
def ofSubtype : KummerAlgebra (fun j : {i // P i} ↦ a j) w →ₐ[B] KummerAlgebra a w :=
  lift (fun j ↦ root a w j) fun j ↦ root_pow a w j

/-- `ofSubtype` sends $t_j$ to $t_j$. -/
@[simp]
theorem ofSubtype_root (j : {i // P i}) :
    ofSubtype a w P (root _ w j) = root a w j :=
  lift_root _ _ j

/-- The algebra of the whole family as an algebra over that of a part of it. -/
abbrev algebraOfSubtype :
    Algebra (KummerAlgebra (fun j : {i // P i} ↦ a j) w) (KummerAlgebra a w) :=
  (ofSubtype a w P).toAlgebra

attribute [local instance] algebraOfSubtype

open Classical in
/-- The roots of the members with the property `P` can be adjoined first. -/
def splitEquiv : KummerAlgebra (fun i : {i // ¬ P i} ↦
      algebraMap B (KummerAlgebra (fun j : {i // P i} ↦ a j) w) (a i)) w
    ≃ₐ[KummerAlgebra (fun j : {i // P i} ↦ a j) w] KummerAlgebra a w :=
  let f : KummerAlgebra (fun i : {i // ¬ P i} ↦
      algebraMap B (KummerAlgebra (fun j : {i // P i} ↦ a j) w) (a i)) w
      →ₐ[KummerAlgebra (fun j : {i // P i} ↦ a j) w] KummerAlgebra a w :=
    lift (fun i ↦ root a w i) fun i ↦ by
      rw [root_pow, ← IsScalarTower.algebraMap_apply]
  let g : KummerAlgebra a w →ₐ[B] KummerAlgebra (fun i : {i // ¬ P i} ↦
      algebraMap B (KummerAlgebra (fun j : {i // P i} ↦ a j) w) (a i)) w :=
    lift (fun i ↦ if h : P i then algebraMap _ _ (root (fun j : {i // P i} ↦ a j) w ⟨i, h⟩)
      else root _ w ⟨i, h⟩) fun i ↦ by
        split_ifs with h
        · rw [← map_pow, root_pow, ← IsScalarTower.algebraMap_apply]
        · rw [root_pow, ← IsScalarTower.algebraMap_apply]
  have h1 : (f.restrictScalars B).comp g = .id B _ := by
    ext i
    by_cases h : P i
    · simp [f, g, h, RingHom.algebraMap_toAlgebra]
    · simp [f, g, h]
  have h2 : g.comp (ofSubtype a w P) = IsScalarTower.toAlgHom B _ _ := by
    ext j
    simp [g, j.2]
  AlgEquiv.ofBijective f ⟨Function.LeftInverse.injective (g := g) fun x ↦ by
    induction x using induction_on with
    | h1 b => rw [f.commutes]; exact DFunLike.congr_fun h2 b
    | h2 x y hx hy => rw [map_add, map_add, hx, hy]
    | h3 x i hx => rw [map_mul, map_mul, hx]; simp [f, g, i.2],
    Function.RightInverse.surjective (g := g) (DFunLike.congr_fun h1)⟩

end Split

/-! ### Localization of the base -/

section BaseChange

variable (A : Type*) [CommRing A] [Algebra B A]

/-- The base change of the algebra along a homomorphism `B ⟶ A`. -/
def baseChangeEquiv :
    A ⊗[B] KummerAlgebra a w ≃ₐ[A] KummerAlgebra (fun i ↦ algebraMap B A (a i)) w :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId _ _)
      (lift (root _ w) fun i ↦ by rw [root_pow, ← IsScalarTower.algebraMap_apply])
      fun _ _ ↦ .all _ _)
    (lift (fun i ↦ 1 ⊗ₜ root a w i) fun i ↦ by
      rw [Algebra.TensorProduct.tmul_pow, root_pow, one_pow,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul])
    (by ext i; simp)
    (by ext i; simp)

/-- The homomorphism of Kummer algebras given by a homomorphism `B ⟶ A`. -/
def map : KummerAlgebra a w →ₐ[B] KummerAlgebra (fun i ↦ algebraMap B A (a i)) w :=
  lift (root _ w) fun i ↦ by rw [root_pow, ← IsScalarTower.algebraMap_apply]

/-- `map` sends $t_i$ to $t_i$. -/
@[simp]
theorem map_root (i : ι) : map a w A (root a w i) = root _ w i :=
  lift_root _ _ i

/-- Localization of the base localizes the algebra. -/
theorem isLocalization_map (M : Submonoid B) [IsLocalization M A] :
    letI := (map a w A).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (KummerAlgebra a w) M)
      (KummerAlgebra (fun i ↦ algebraMap B A (a i)) w) := by
  let := (map a w A).toAlgebra
  refine (Algebra.isLocalization_iff_isPushout M A).2 (.symm ⟨IsBaseChange.of_equiv
    (baseChangeEquiv a w A).toLinearEquiv fun x ↦ ?_⟩)
  have h : ((baseChangeEquiv a w A).toAlgHom.restrictScalars B).comp
      Algebra.TensorProduct.includeRight = map a w A := by
    ext i
    simp [baseChangeEquiv]
  exact DFunLike.congr_fun h x

end BaseChange

end KummerAlgebra
