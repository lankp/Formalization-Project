/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorLeftPropertyP
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryProducts
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleComposition
public import Preliminaries.Categories.EqToHomAbsorption
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.Algebra.DualNumber
public import Preliminaries.DifferentialGradedAlgebra.BarResolution
public import Preliminaries.DifferentialGradedAlgebra.LeftModule
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra
public import Preliminaries.DifferentialGradedAlgebra.Module.Restriction
import Mathlib.Tactic.LinearCombination

/-!
# The differential graded algebra $Q[y\mid\partial(y)=f]$ and its modules

Let `f` be an element of a commutative ring `Q`. The algebra $A=Q[y\mid\partial(y)=f]$, with `y` of
homological degree one and $y^2=0$, is a differential graded `Q`-algebra with an augmentation $A\to
Q/(f)$. A complex `U` of `Q`-modules in degrees $j\ge0$ with maps $\sigma\colon U_j\to U_{j+1}$ such
that $\partial\sigma+\sigma\partial=f$ and $\sigma^2=0$ is a differential graded `A`-module, on
which `y` acts as `σ`.

## Main definitions

* `DifferentialGradedAlgebra.hypersurfaceAlgebra`: the algebra $Q[y\mid\partial(y)=f]$
* `DifferentialGradedAlgebra.hypersurfaceAugmentation`: the augmentation to $Q/(f)$
* `DifferentialGraded.LeftModule.hypersurfaceModule`: the module given by `U` and `σ`

## Implementation notes

The underlying algebra is `DualNumber Q`. The underlying module is $\bigoplus_jU_j$ with $U_j$ in
degree $-j$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 2.2.1.

## Tags

differential graded algebra, hypersurface, homotopy
-/

@[expose] public section

universe u

open DirectSum

namespace DifferentialGradedAlgebra

variable {Q : Type u} [CommRing Q] (f : Q)

/-- The grading of $Q[y]/(y^2)$ with `y` in degree $-1$. -/
def exteriorGrading (Q : Type u) [CommRing Q] (n : ℤ) : Submodule Q (DualNumber Q) where
  carrier := {x | (n ≠ 0 → x.fst = 0) ∧ (n ≠ -1 → x.snd = 0)}
  add_mem' hx hy := ⟨fun h ↦ by rw [TrivSqZeroExt.fst_add, hx.1 h, hy.1 h, add_zero],
    fun h ↦ by rw [TrivSqZeroExt.snd_add, hx.2 h, hy.2 h, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' r x hx := ⟨fun h ↦ by rw [TrivSqZeroExt.fst_smul, hx.1 h, smul_zero],
    fun h ↦ by rw [TrivSqZeroExt.snd_smul, hx.2 h, smul_zero]⟩

/-- An element $a+by$ of $Q[y]/(y^2)$ has degree `n` if and only if $a=0$ or $n=0$, and $b=0$ or
$n=-1$. -/
theorem mem_exteriorGrading {n : ℤ} {x : DualNumber Q} :
    x ∈ exteriorGrading Q n ↔ (n ≠ 0 → x.fst = 0) ∧ (n ≠ -1 → x.snd = 0) :=
  Iff.rfl

/-- The scalars of $Q[y]/(y^2)$ have degree `0`. -/
theorem inl_mem_exteriorGrading (q : Q) :
    (TrivSqZeroExt.inl q : DualNumber Q) ∈ exteriorGrading Q 0 :=
  ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩

/-- The multiples of `y` in $Q[y]/(y^2)$ have degree `-1`. -/
theorem inr_mem_exteriorGrading (q : Q) :
    (TrivSqZeroExt.inr q : DualNumber Q) ∈ exteriorGrading Q (-1) :=
  ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩

/-- The decomposition of the elements of $Q[y]/(y^2)$. -/
noncomputable def exteriorDecompose : DualNumber Q →ₗ[Q] ⨁ n, exteriorGrading Q n :=
  DirectSum.lof Q ℤ (fun n ↦ exteriorGrading Q n) 0 ∘ₗ
      ((TrivSqZeroExt.inlAlgHom Q Q Q).toLinearMap ∘ₗ TrivSqZeroExt.fstHom Q Q Q).codRestrict _
        (fun x ↦ inl_mem_exteriorGrading x.fst) +
    DirectSum.lof Q ℤ (fun n ↦ exteriorGrading Q n) (-1) ∘ₗ
      (TrivSqZeroExt.inrHom Q Q ∘ₗ TrivSqZeroExt.sndHom Q Q).codRestrict _
        (fun x ↦ inr_mem_exteriorGrading x.snd)

/-- The decomposition into homogeneous elements of an element of degree `n` of $Q[y]/(y^2)$ consists
of this element alone, in degree `n`. -/
theorem exteriorDecompose_coe {n : ℤ} (x : exteriorGrading Q n) :
    exteriorDecompose (x : DualNumber Q) = DirectSum.lof Q ℤ (fun n ↦ exteriorGrading Q n) n x := by
  obtain ⟨x, hx⟩ := x
  have h0 (hn : n ≠ 0) : (((TrivSqZeroExt.inlAlgHom Q Q Q).toLinearMap ∘ₗ
      TrivSqZeroExt.fstHom Q Q Q).codRestrict (exteriorGrading Q 0)
        (fun x ↦ inl_mem_exteriorGrading x.fst)) x = 0 :=
    Subtype.ext (congrArg TrivSqZeroExt.inl (hx.1 hn))
  have h1 (hn : n ≠ -1) : ((TrivSqZeroExt.inrHom Q Q ∘ₗ
      TrivSqZeroExt.sndHom Q Q).codRestrict (exteriorGrading Q (-1))
        (fun x ↦ inr_mem_exteriorGrading x.snd)) x = 0 :=
    Subtype.ext (congrArg TrivSqZeroExt.inr (hx.2 hn))
  rw [exteriorDecompose, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hn : n = 0
  · subst hn
    rw [h1 (by lia), map_zero, add_zero]
    exact congrArg _ (Subtype.ext (TrivSqZeroExt.ext rfl (hx.2 (by lia)).symm))
  · by_cases hn' : n = -1
    · subst hn'
      rw [h0 hn, map_zero, zero_add]
      exact congrArg _ (Subtype.ext (TrivSqZeroExt.ext (hx.1 hn).symm rfl))
    · rw [h0 hn, h1 hn', map_zero, map_zero, add_zero]
      have h : (⟨x, hx⟩ : exteriorGrading Q n) = 0 :=
        Subtype.ext (TrivSqZeroExt.ext (hx.1 hn) (hx.2 hn'))
      rw [h, map_zero]

/-- The algebra $Q[y]/(y^2)$ is graded with `y` in degree $-1$. -/
noncomputable instance : GradedAlgebra (exteriorGrading Q) :=
  { Decomposition.ofLinearMap (exteriorGrading Q) exteriorDecompose
      (LinearMap.ext fun x ↦ by
        rw [exteriorDecompose, LinearMap.comp_add, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          DirectSum.coeLinearMap_lof, DirectSum.coeLinearMap_lof]
        exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x)
      (DirectSum.linearMap_ext Q fun n ↦ LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
          exteriorDecompose_coe]
        rfl) with
    one_mem := inl_mem_exteriorGrading 1
    mul_mem := fun i j x y hx hy ↦ by
      rw [mem_exteriorGrading] at hx hy ⊢
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [TrivSqZeroExt.fst_mul]
        by_cases hi : i = 0
        · rw [hy.1 (by lia), mul_zero]
        · rw [hx.1 hi, zero_mul]
      · rw [TrivSqZeroExt.snd_mul]
        by_cases hi : i = 0
        · rw [hy.2 (by lia), hx.2 (by lia), smul_zero, smul_zero, add_zero]
        · by_cases hi' : i = -1
          · rw [hx.1 hi, hy.1 (by lia), zero_smul, MulOpposite.op_zero, zero_smul, add_zero]
          · rw [hx.1 hi, hx.2 hi', zero_smul, smul_zero, add_zero] }

/-- The derivation $a+by\mapsto fb$ of $Q[y]/(y^2)$. -/
noncomputable def hypersurfaceD : DualNumber Q →ₗ[Q] DualNumber Q :=
  (TrivSqZeroExt.inlAlgHom Q Q Q).toLinearMap ∘ₗ LinearMap.mulLeft Q f ∘ₗ TrivSqZeroExt.sndHom Q Q

/-- The differential of $Q[y\mid\partial(y)=f]$ sends $a+by$ to `fb`. -/
theorem hypersurfaceD_apply (x : DualNumber Q) :
    hypersurfaceD f x = TrivSqZeroExt.inl (f * x.snd) :=
  rfl

/-- The Leibniz rule for $x\mapsto f\,x_1$ on the dual numbers $x=x_0+x_1y$, where `s` is the sign
of the degree of `x`. -/
private theorem inl_mul_snd_mul_eq (x y : DualNumber Q) {s : ℤ} (h1 : s * x.fst = x.fst)
    (h2 : s * x.snd = -x.snd) :
    (TrivSqZeroExt.inl (f * (x * y).snd) : DualNumber Q) =
      TrivSqZeroExt.inl (f * x.snd) * y + s • (x * TrivSqZeroExt.inl (f * y.snd)) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_smul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    rw [zsmul_eq_mul]
    linear_combination -(f * y.snd) * h1
  · simp only [TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_smul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [zsmul_eq_mul]
    linear_combination -(f * y.snd) * h2

/-- The differential graded algebra $Q[y\mid\partial(y)=f]$ with `y` of homological degree one
[Avr98, Remark 2.2.1]. -/
noncomputable def hypersurfaceAlgebra : DifferentialGradedAlgebra.{u, u} Q where
  A := DualNumber Q
  grading := exteriorGrading Q
  d := hypersurfaceD f
  d_comp_d := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, hypersurfaceD_apply, hypersurfaceD_apply, TrivSqZeroExt.snd_inl,
      mul_zero, TrivSqZeroExt.inl_zero, LinearMap.zero_apply]
  d_mem n x hx := by
    rw [hypersurfaceD_apply]
    by_cases hn : n = -1
    · subst hn
      exact inl_mem_exteriorGrading _
    · rw [hx.2 hn, mul_zero, TrivSqZeroExt.inl_zero]
      exact zero_mem _
  leibniz n m x y hx hy := by
    rw [hypersurfaceD_apply, hypersurfaceD_apply, hypersurfaceD_apply]
    refine inl_mul_snd_mul_eq f x y ?_ ?_
    · by_cases hn : n = 0
      · simp [hn]
      · rw [hx.1 hn, mul_zero]
    · by_cases hn : n = -1
      · simp [hn]
      · rw [hx.2 hn, mul_zero, neg_zero]

variable {f} in
/-- The algebra $Q[y\mid\partial(y)=f]$ vanishes in negative homological degrees. -/
theorem hypersurfaceAlgebra_grading_eq_bot (n : ℤ) (hn : 0 < n) :
    (hypersurfaceAlgebra f).grading n = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx ↦ TrivSqZeroExt.ext (hx.1 (by lia)) (hx.2 (by lia))

/-- The generator `y` of $Q[y\mid\partial(y)=f]$. -/
noncomputable def hypersurfaceVariable : (hypersurfaceAlgebra f).A :=
  (DualNumber.eps : DualNumber Q)

/-- The generator `y` of $Q[y\mid\partial(y)=f]$ has degree `-1`, that is, homological degree
one. -/
theorem hypersurfaceVariable_mem :
    hypersurfaceVariable f ∈ (hypersurfaceAlgebra f).grading (-1) :=
  inr_mem_exteriorGrading 1

/-- The generator `y` of $Q[y\mid\partial(y)=f]$ has square zero. -/
theorem hypersurfaceVariable_mul_self : hypersurfaceVariable f * hypersurfaceVariable f = 0 :=
  DualNumber.eps_mul_eps

/-- The differential of the generator `y` of $Q[y\mid\partial(y)=f]$ is $f\cdot1$. -/
theorem hypersurfaceAlgebra_d_variable :
    (hypersurfaceAlgebra f).d (hypersurfaceVariable f) = f • 1 := by
  change (TrivSqZeroExt.inl (f * 1) : DualNumber Q) = f • 1
  rw [mul_one, ← TrivSqZeroExt.inl_one, ← TrivSqZeroExt.inl_smul, smul_eq_mul, mul_one]

/-- An element of $Q[y]/(y^2)$ is $a+by$. -/
theorem dualNumber_eq (x : DualNumber Q) : x = x.fst • 1 + x.snd • DualNumber.eps := by
  rw [← DualNumber.inr_eq_smul_eps, ← TrivSqZeroExt.inl_one, ← TrivSqZeroExt.inl_smul,
    smul_eq_mul, mul_one, TrivSqZeroExt.inl_fst_add_inr_snd_eq]

/-- An element of $Q[y\mid\partial(y)=f]$ is $a+by$. -/
theorem hypersurfaceAlgebra_exists_eq (x : (hypersurfaceAlgebra f).A) :
    ∃ a b : Q, x = a • 1 + b • hypersurfaceVariable f :=
  ⟨_, _, dualNumber_eq x⟩

/-- A homogeneous element of $Q[y\mid\partial(y)=f]$ is a multiple of one or of `y`. -/
theorem hypersurfaceAlgebra_eq_of_mem {n : ℤ} {x : (hypersurfaceAlgebra f).A}
    (hx : x ∈ (hypersurfaceAlgebra f).grading n) :
    x = 0 ∨ (n = 0 ∧ ∃ a : Q, x = a • 1) ∨ (n = -1 ∧ ∃ b : Q, x = b • hypersurfaceVariable f) := by
  have h := dualNumber_eq x
  replace hx : (n ≠ 0 → TrivSqZeroExt.fst x = 0) ∧ (n ≠ -1 → TrivSqZeroExt.snd x = 0) := hx
  by_cases h0 : n = 0
  · rw [hx.2 (by lia), zero_smul, add_zero] at h
    exact Or.inr (Or.inl ⟨h0, _, h⟩)
  · rw [hx.1 h0, zero_smul, zero_add] at h
    by_cases h1 : n = -1
    · exact Or.inr (Or.inr ⟨h1, _, h⟩)
    · rw [hx.2 h1, zero_smul] at h
      exact Or.inl h

/-- The augmentation $Q[y\mid\partial(y)=f]\to Q/(f)$. -/
noncomputable def hypersurfaceAugmentation :
    (hypersurfaceAlgebra f).Hom (degreeZero Q (Q ⧸ Ideal.span {f})) where
  toAlgebraHom := (Ideal.Quotient.mkₐ Q (Ideal.span {f})).comp (TrivSqZeroExt.fstHom Q Q Q)
  map_grading n x hx := by
    by_cases hn : n = 0
    · subst hn
      exact (degreeZeroGrading_zero Q _).ge trivial
    · have h : TrivSqZeroExt.fst (show DualNumber Q from x) = 0 := hx.1 hn
      change Ideal.Quotient.mk _ (TrivSqZeroExt.fst (show DualNumber Q from x)) ∈ _
      rw [h, map_zero]
      exact zero_mem _
  map_d x := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩)

end DifferentialGradedAlgebra

namespace DifferentialGraded.LeftModule

open DifferentialGradedAlgebra

section Total

variable {Q : Type u} [CommRing Q] (U : ℕ → Type u) [∀ j, AddCommGroup (U j)]
  [∀ j, Module Q (U j)]

/-- The elements of degree `n` of $\bigoplus_jU_j$, for $U_j$ in degree $-j$. -/
def totalGrading (n : ℤ) : Submodule Q (⨁ j, U j) where
  carrier := {x | ∀ j : ℕ, (j : ℤ) ≠ -n → x j = 0}
  add_mem' hx hy j hj := by rw [DirectSum.add_apply, hx j hj, hy j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r x hx j hj := by rw [DirectSum.smul_apply, hx j hj, smul_zero]

variable {U} in
/-- The elements of the summand $U_j$ of $\bigoplus_jU_j$ have degree `-j`. -/
theorem lof_mem_totalGrading {j : ℕ} {n : ℤ} (h : (j : ℤ) = -n) (u : U j) :
    DirectSum.lof Q ℕ U j u ∈ totalGrading (Q := Q) U n := fun i hi ↦
  DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; exact hi h)

/-- An element of degree `n` of $\bigoplus_jU_j$ is zero or an element of $U_{-n}$. -/
theorem eq_zero_or_exists_eq_lof {n : ℤ} {x : ⨁ j, U j} (hx : x ∈ totalGrading (Q := Q) U n) :
    x = 0 ∨ ∃ (j : ℕ) (u : U j), n = -(j : ℤ) ∧ x = DirectSum.lof Q ℕ U j u := by
  by_cases hn : ∃ j : ℕ, n = -(j : ℤ)
  · obtain ⟨j, hj⟩ := hn
    refine Or.inr ⟨j, x j, hj, DFinsupp.ext fun i ↦ ?_⟩
    by_cases hi : i = j
    · subst hi
      exact (DirectSum.lof_apply Q i (x i)).symm
    · exact (hx i (by lia)).trans (DirectSum.of_eq_of_ne _ _ _ hi).symm
  · exact Or.inl (DFinsupp.ext fun i ↦ hx i fun hi ↦ hn ⟨i, by lia⟩)

/-- The decomposition of $\bigoplus_jU_j$ by degrees. -/
noncomputable instance : Decomposition (totalGrading (Q := Q) U) :=
  Decomposition.ofLinearMap _
    (DirectSum.toModule Q ℕ _ fun j ↦ DirectSum.lof Q ℤ (fun n ↦ totalGrading (Q := Q) U n) (-j) ∘ₗ
      (DirectSum.lof Q ℕ U j).codRestrict _ fun u ↦ lof_mem_totalGrading (neg_neg _).symm u)
    (DirectSum.linearMap_ext Q fun j ↦ LinearMap.ext fun u ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.comp_apply,
        DirectSum.coeLinearMap_lof]
      rfl)
    (DirectSum.linearMap_ext Q fun n ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
      obtain rfl | ⟨j, u, rfl, rfl⟩ := eq_zero_or_exists_eq_lof U hx
      · have h : (⟨0, hx⟩ : totalGrading (Q := Q) U n) = 0 := rfl
        rw [h, map_zero]
        exact map_zero _
      · exact DirectSum.toModule_lof Q j u)

variable {U}

/-- The map $(u_j)\mapsto(\partial u_{j+1})$ on $\bigoplus_jU_j$. -/
noncomputable def totalDel (del : ∀ j, U (j + 1) →ₗ[Q] U j) : Module.End Q (⨁ j, U j) :=
  DirectSum.toModule Q ℕ _ fun
    | 0 => 0
    | j + 1 => DirectSum.lof Q ℕ U j ∘ₗ del j

/-- The map $(u_j)\mapsto(\sigma u_{j-1})$ on $\bigoplus_jU_j$. -/
noncomputable def totalSig (sig : ∀ j, U j →ₗ[Q] U (j + 1)) : Module.End Q (⨁ j, U j) :=
  DirectSum.toModule Q ℕ _ fun j ↦ DirectSum.lof Q ℕ U (j + 1) ∘ₗ sig j

variable (del : ∀ j, U (j + 1) →ₗ[Q] U j) (sig : ∀ j, U j →ₗ[Q] U (j + 1))

/-- The differential of $\bigoplus_jU_j$ is zero on $U_0$. -/
theorem totalDel_lof_zero (u : U 0) : totalDel del (DirectSum.lof Q ℕ U 0 u) = 0 :=
  DirectSum.toModule_lof Q 0 _

/-- The differential of $\bigoplus_jU_j$ is the given map $\partial\colon U_{j+1}\to U_j$ on the
summand $U_{j+1}$. -/
theorem totalDel_lof_succ (j : ℕ) (u : U (j + 1)) :
    totalDel del (DirectSum.lof Q ℕ U (j + 1) u) = DirectSum.lof Q ℕ U j (del j u) :=
  DirectSum.toModule_lof Q (j + 1) _

/-- The endomorphism $\sigma$ of $\bigoplus_jU_j$ is the given map $\sigma\colon U_j\to U_{j+1}$ on
the summand $U_j$. -/
theorem totalSig_lof (j : ℕ) (u : U j) :
    totalSig sig (DirectSum.lof Q ℕ U j u) = DirectSum.lof Q ℕ U (j + 1) (sig j u) :=
  DirectSum.toModule_lof Q j _

variable {f : Q} (hdd : ∀ j, del j ∘ₗ del (j + 1) = 0) (hss : ∀ j, sig (j + 1) ∘ₗ sig j = 0)
  (hds0 : del 0 ∘ₗ sig 0 = f • LinearMap.id)
  (hds : ∀ j, del (j + 1) ∘ₗ sig (j + 1) + sig j ∘ₗ del j = f • LinearMap.id)

include hdd in
/-- If the composites $\partial\colon U_{j+2}\to U_{j+1}\to U_j$ are zero, then the differential of
$\bigoplus_jU_j$ has square zero. -/
theorem totalDel_totalDel : totalDel del ∘ₗ totalDel del = 0 :=
  DirectSum.linearMap_ext Q fun j ↦ LinearMap.ext fun u ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rcases j with _ | _ | j
    · rw [totalDel_lof_zero, map_zero]
    · rw [totalDel_lof_succ, totalDel_lof_zero]
    · rw [totalDel_lof_succ, totalDel_lof_succ]
      exact (congrArg _ (LinearMap.congr_fun (hdd j) u)).trans (map_zero _)

include hss in
/-- If the composites $\sigma\colon U_j\to U_{j+1}\to U_{j+2}$ are zero, then the endomorphism
$\sigma$ of $\bigoplus_jU_j$ has square zero. -/
theorem totalSig_mul_self : totalSig sig * totalSig sig = 0 :=
  DirectSum.linearMap_ext Q fun j ↦ LinearMap.ext fun u ↦ by
    change totalSig sig (totalSig sig (DirectSum.lof Q ℕ U j u)) = 0
    rw [totalSig_lof, totalSig_lof]
    exact (congrArg _ (LinearMap.congr_fun (hss j) u)).trans (map_zero _)

include hds0 hds in
/-- If $\partial\sigma=f$ on $U_0$ and $\partial\sigma+\sigma\partial=f$ on each $U_{j+1}$, then
$\partial\sigma+\sigma\partial$ is the multiplication by `f` on $\bigoplus_jU_j$. -/
theorem totalDel_totalSig (x : ⨁ j, U j) :
    totalDel del (totalSig sig x) + totalSig sig (totalDel del x) = f • x := by
  refine LinearMap.congr_fun
    (f := totalDel del ∘ₗ totalSig sig + totalSig sig ∘ₗ totalDel del) (g := f • LinearMap.id)
    (DirectSum.linearMap_ext Q fun j ↦ LinearMap.ext fun u ↦ ?_) x
  change totalDel del (totalSig sig (DirectSum.lof Q ℕ U j u)) +
    totalSig sig (totalDel del (DirectSum.lof Q ℕ U j u)) = f • DirectSum.lof Q ℕ U j u
  rcases j with _ | j
  · rw [totalSig_lof, totalDel_lof_succ, totalDel_lof_zero, map_zero, add_zero, ← map_smul]
    exact congrArg _ (LinearMap.congr_fun hds0 u)
  · rw [totalSig_lof, totalDel_lof_succ, totalDel_lof_succ, totalSig_lof, ← map_add, ← map_smul]
    exact congrArg _ (LinearMap.congr_fun (hds j) u)

/-- The action of $Q[y\mid\partial(y)=f]$ on $\bigoplus_jU_j$ in which `y` acts as `σ`. -/
noncomputable def hypersurfaceAction : (hypersurfaceAlgebra f).A →ₐ[Q] Module.End Q (⨁ j, U j) :=
  DualNumber.lift ⟨(Algebra.ofId Q _, totalSig sig), totalSig_mul_self sig hss,
    fun a ↦ (Algebra.commutes a (totalSig sig)).symm⟩

/-- The generator `y` of $Q[y\mid\partial(y)=f]$ acts on $\bigoplus_jU_j$ as $\sigma$. -/
theorem hypersurfaceAction_variable :
    hypersurfaceAction (f := f) sig hss (hypersurfaceVariable f) = totalSig sig :=
  DualNumber.lift_apply_eps _

/-- The action is compatible with the degrees. -/
private theorem hypersurfaceAction_mem_totalGrading {m n : ℤ} {a : (hypersurfaceAlgebra f).A}
    {x : ⨁ j, U j} (ha : a ∈ (hypersurfaceAlgebra f).grading m)
    (hx : x ∈ totalGrading (Q := Q) U n) :
    hypersurfaceAction (f := f) sig hss a x ∈ totalGrading (Q := Q) U (m + n) := by
  obtain rfl | ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ := hypersurfaceAlgebra_eq_of_mem f ha
  · rw [map_zero]
    exact zero_mem _
  · rw [map_smul, map_one, zero_add]
    exact Submodule.smul_mem _ a hx
  · rw [map_smul, hypersurfaceAction_variable]
    refine Submodule.smul_mem _ a ?_
    obtain rfl | ⟨j, u, rfl, rfl⟩ := eq_zero_or_exists_eq_lof U hx
    · rw [map_zero]
      exact zero_mem _
    · rw [totalSig_lof]
      exact lof_mem_totalGrading (by push_cast; ring) _

private theorem totalDel_mem_totalGrading {n : ℤ} {x : ⨁ j, U j}
    (hx : x ∈ totalGrading (Q := Q) U n) : totalDel del x ∈ totalGrading (Q := Q) U (n + 1) := by
  obtain rfl | ⟨_ | j, u, rfl, rfl⟩ := eq_zero_or_exists_eq_lof U hx
  · rw [map_zero]
    exact zero_mem _
  · rw [totalDel_lof_zero]
    exact zero_mem _
  · rw [totalDel_lof_succ]
    exact lof_mem_totalGrading (by push_cast; ring) _

include hds0 hds in
/-- The Leibniz rule for the action. -/
private theorem totalDel_hypersurfaceAction {m : ℤ} {a : (hypersurfaceAlgebra f).A}
    (ha : a ∈ (hypersurfaceAlgebra f).grading m) (x : ⨁ j, U j) :
    totalDel del (hypersurfaceAction (f := f) sig hss a x) =
      hypersurfaceAction (f := f) sig hss ((hypersurfaceAlgebra f).d a) x +
        (m.negOnePow : ℤ) • hypersurfaceAction (f := f) sig hss a (totalDel del x) := by
  obtain rfl | ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ := hypersurfaceAlgebra_eq_of_mem f ha
  · simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  · have h1 : (hypersurfaceAlgebra f).d (a • 1) = 0 := by
      rw [map_smul, DifferentialGradedAlgebra.d_one, smul_zero]
    rw [h1, map_zero, map_smul, map_one, Int.negOnePow_zero, Units.val_one, one_smul,
      LinearMap.zero_apply, zero_add]
    exact (totalDel del).map_smul a x
  · have h := totalDel_totalSig del sig hds0 hds x
    rw [map_smul, map_smul, map_smul, hypersurfaceAction_variable,
      hypersurfaceAlgebra_d_variable, map_smul, map_one, Int.negOnePow_neg,
      Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]
    change totalDel del (a • totalSig sig x) = a • f • x + -(a • totalSig sig (totalDel del x))
    rw [map_smul, ← h, smul_add, add_neg_cancel_right]

/-- A complex `U` of `Q`-modules with maps `σ` such that $\partial\sigma+\sigma\partial=f$ and
$\sigma^2=0$, as a differential graded module over $Q[y\mid\partial(y)=f]$ with $yu=\sigma(u)$
[Avr98, Remark 2.2.1]. -/
noncomputable def hypersurfaceModule : LeftModule (hypersurfaceAlgebra f) :=
  letI : Module (hypersurfaceAlgebra f).A (⨁ j, U j) :=
    Module.compHom _ (hypersurfaceAction (f := f) sig hss).toRingHom
  { M := ⨁ j, U j
    isScalarTower := ⟨fun r a x ↦
      LinearMap.congr_fun (map_smul (hypersurfaceAction (f := f) sig hss) r a) x⟩
    grading := totalGrading U
    smul_mem := fun _ _ _ _ ha hx ↦ by
      exact hypersurfaceAction_mem_totalGrading sig hss ha hx
    d := totalDel del
    d_comp_d := totalDel_totalDel del hdd
    d_mem := fun _ _ hx ↦ by
      exact totalDel_mem_totalGrading del hx
    leibniz := fun _ _ _ x ha _ ↦ by
      exact totalDel_hypersurfaceAction del sig hss hds0 hds ha x }

end Total

end DifferentialGraded.LeftModule
