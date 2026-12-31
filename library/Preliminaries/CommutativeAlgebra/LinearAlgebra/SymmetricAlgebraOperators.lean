/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.LinearAlgebra.SymmetricAlgebraCommute
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise

/-!
# The action of a symmetric algebra given by commuting homogeneous operators

Let $E$ and $W_n$, $n \in \mathbb{Z}$, be modules over a commutative ring and $E \times W_n \to
W_{n+d}$ bilinear maps such that the operators given by the elements of $E$ commute.  Then
$\operatorname{Sym}(E)$ acts on $\bigoplus_n W_n$, and $\operatorname{Sym}^i(E)$ sends $W_n$ to
$W_{n+di}$.  The components of this action are described; they are compatible with semilinear maps.

## Main definitions

* `SymmetricAlgebra.actComponent`: the maps $\operatorname{Sym}(E) \times W_n \to W_l$.

## Main results

* `SymmetricAlgebra.actComponent_mul`, `SymmetricAlgebra.actComponent_ι`: the associativity, and the
  action of the generators.
* `SymmetricAlgebra.map_actComponent`: the compatibility with semilinear maps.
* `SymmetricAlgebra.finite_mvPolynomial_operatorEnd_of_linearEquiv`: the transport of finiteness
  over a polynomial ring.

## Tags

symmetric algebra, graded module
-/

@[expose] public section

open DirectSum

namespace SymmetricAlgebra

section Action

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] [Module R E]
  {W : ℤ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)] {d : ℤ}
  (b : ∀ n, E →ₗ[R] W n →ₗ[R] W (n + d))

/-- The endomorphism of degree $d$ of $\bigoplus_n W_n$ given by $v \in E$, for bilinear maps
$E \times W_n \to W_{n+d}$. -/
def operatorEnd : E →ₗ[R] Module.End R (⨁ n, W n) where
  toFun v := homogeneousEnd d fun n ↦ b n v
  map_add' v w := DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun x ↦ by simp
  map_smul' r v := DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun x ↦ by simp

/-- The endomorphism `operatorEnd b v` is homogeneous of degree $d$, with the maps $b_n(v, -)$ as
its components. -/
theorem operatorEnd_apply (v : E) : operatorEnd b v = homogeneousEnd d fun n ↦ b n v := rfl

/-- The value of `operatorEnd b v` on an element of degree $n$. -/
theorem operatorEnd_of (v : E) (n : ℤ) (x : W n) :
    operatorEnd b v (of W n x) = of W (n + d) (b n v x) := homogeneousEnd_of d _ n x

variable (hb : ∀ n v w (x : W n), b (n + d) v (b n w x) = b (n + d) w (b n v x))
include hb

/-- The endomorphisms `operatorEnd b v` commute if the maps `b` do. -/
theorem commute_operatorEnd (v w : E) : Commute (operatorEnd b v) (operatorEnd b w) :=
  commute_homogeneousEnd d d _ _ fun n x ↦ congrArg (of W _) (hb n v w x)

/-- Let $E \times W_n \to W_{n+d}$ be bilinear maps such that the operators of the elements of $E$
commute.  They define an action of the symmetric algebra of $E$ on $\bigoplus_n W_n$
(`SymmetricAlgebra.liftOfCommute`).  This is its component $\operatorname{Sym}(E) \times W_n \to
W_l$. -/
def actComponent (n l : ℤ) : SymmetricAlgebra R E →ₗ[R] W n →ₗ[R] W l :=
  LinearMap.mk₂ R (fun a x ↦ DirectSum.component R ℤ W l
    (liftOfCommute (operatorEnd b) (commute_operatorEnd b hb) a (lof R ℤ W n x)))
    (by simp) (by simp) (by simp) (by simp)

/-- The definition of `actComponent`. -/
theorem actComponent_apply (n l : ℤ) (a : SymmetricAlgebra R E) (x : W n) :
    actComponent b hb n l a x = DirectSum.component R ℤ W l
      (liftOfCommute (operatorEnd b) (commute_operatorEnd b hb) a (lof R ℤ W n x)) := rfl

/-- The unit of the symmetric algebra acts as the identity. -/
theorem actComponent_one (n : ℤ) (x : W n) : actComponent b hb n n 1 x = x := by
  rw [actComponent_apply, map_one]
  exact DirectSum.component.lof_self R n x

/-- An element $v$ of $E$ acts by the given map $W_n \to W_{n+d}$. -/
theorem actComponent_ι (n : ℤ) (v : E) (x : W n) :
    actComponent b hb n (n + d) (ι R E v) x = b n v x := by
  rw [actComponent_apply, liftOfCommute_ι, lof_eq_of, operatorEnd_of]
  exact DirectSum.component.lof_self R (n + d) _

/-- An element of $\operatorname{Sym}^i(E)$ sends $W_n$ into $W_{n+di}$. -/
theorem lof_actComponent {n i l : ℤ} (h : n + d * i = l) {a : SymmetricAlgebra R E}
    (ha : a ∈ SymPow.symmetricPowerInt i R E) (x : W n) :
    lof R ℤ W l (actComponent b hb n l a x) =
      liftOfCommute (operatorEnd b) (commute_operatorEnd b hb) a (lof R ℤ W n x) := by
  have ha' : a ∈ homogeneousSubmodule R E d (d * i) := by
    obtain k | k := i
    · exact mul_comm d (k : ℤ) ▸ pow_range_ι_le_homogeneousSubmodule d k ha
    · obtain rfl : a = 0 := (Submodule.mem_bot R).1
        (SymPow.symmetricPowerInt_eq_bot_of_neg R E (Int.negSucc_lt_zero k) ▸ ha)
      exact Submodule.zero_mem _
  let := moduleOfCommute (operatorEnd b) (commute_operatorEnd b hb)
  obtain ⟨w, hw⟩ := (gradedSMul_moduleOfCommute (operatorEnd b) (commute_operatorEnd b hb)
    fun v n x ↦ ⟨_, operatorEnd_of b v n x⟩).smul_mem ha'
    (⟨x, rfl⟩ : lof R ℤ W n x ∈ LinearMap.range (lof R ℤ W n))
  obtain rfl : d * i + n = l := by lia
  rw [actComponent_apply]
  exact (congrArg (fun z ↦ lof R ℤ W _ (DirectSum.component R ℤ W _ z)) hw.symm).trans
    ((congrArg _ (DirectSum.component.lof_self R _ w)).trans hw)

/-- The action is associative. -/
theorem actComponent_mul {n i m l : ℤ} (h : n + d * i = m) {a : SymmetricAlgebra R E}
    (ha : a ∈ SymPow.symmetricPowerInt i R E) (c : SymmetricAlgebra R E) (x : W n) :
    actComponent b hb m l c (actComponent b hb n m a x) = actComponent b hb n l (a * c) x := by
  rw [actComponent_apply, lof_actComponent b hb h ha, mul_comm, actComponent_apply, map_mul,
    Module.End.mul_apply]

end Action

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
  {E F : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module S F] (u : E →ₛₗ[φ] F)
  {W V : ℤ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
  [∀ n, AddCommGroup (V n)] [∀ n, Module S (V n)] (ρ : ∀ n, W n →ₛₗ[φ] V n) {d : ℤ}
  (b : ∀ n, E →ₗ[R] W n →ₗ[R] W (n + d))
  (hb : ∀ n v w (x : W n), b (n + d) v (b n w x) = b (n + d) w (b n v x))
  (b' : ∀ n, F →ₗ[S] V n →ₗ[S] V (n + d))
  (hb' : ∀ n v w (x : V n), b' (n + d) v (b' n w x) = b' (n + d) w (b' n v x))
  (hρ : ∀ n v x, ρ (n + d) (b n v x) = b' n (u v) (ρ n x))
include hρ

/-- Semilinear maps $E \to F$ and $W_n \to V_n$ which commute with the operators commute with the
actions of the symmetric algebras. -/
theorem map_liftOfCommute_operatorEnd (a : SymmetricAlgebra R E) (z : ⨁ n, W n) :
    DirectSum.map (fun n ↦ (ρ n).toAddMonoidHom)
        (liftOfCommute (operatorEnd b) (commute_operatorEnd b hb) a z) =
      liftOfCommute (operatorEnd b') (commute_operatorEnd b' hb') (mapₛₗ φ u a)
        (DirectSum.map (fun n ↦ (ρ n).toAddMonoidHom) z) := by
  induction a using SymmetricAlgebra.induction generalizing z with
  | algebraMap r =>
    rw [AlgHom.commutes, mapₛₗ_algebraMap, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply]
    refine DFinsupp.ext fun n ↦ ?_
    exact (DirectSum.map_apply _ _ _).trans (((ρ n).map_smulₛₗ r (z n)).trans
      (congrArg (φ r • ·) (DirectSum.map_apply (fun n ↦ (ρ n).toAddMonoidHom) n z).symm))
  | ι x =>
    rw [liftOfCommute_ι, mapₛₗ_ι, liftOfCommute_ι]
    induction z using DirectSum.induction_on with
    | zero => simp
    | of n y =>
      rw [operatorEnd_of, DirectSum.map_of, DirectSum.map_of, operatorEnd_of]
      exact congrArg _ (hρ n x y)
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | mul a c ha hc =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hc]
  | add a c ha hc =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hc]

/-- Semilinear maps $E \to F$ and $W_n \to V_n$ which commute with the operators commute with the
components of the actions of the symmetric algebras. -/
theorem map_actComponent (n l : ℤ) (a : SymmetricAlgebra R E) (x : W n) :
    ρ l (actComponent b hb n l a x) = actComponent b' hb' n l (mapₛₗ φ u a) (ρ n x) := by
  have h := congrArg (fun z : ⨁ n, V n ↦ z l)
    (map_liftOfCommute_operatorEnd φ u ρ b hb b' hb' hρ a (lof R ℤ W n x))
  refine ((DirectSum.map_apply _ _ _).symm.trans h).trans ?_
  exact congrArg (fun z : ⨁ n, V n ↦ (liftOfCommute (operatorEnd b') (commute_operatorEnd b' hb')
    (mapₛₗ φ u a) z) l) (DirectSum.map_of _ _ _)

end Map

section Finite

variable {R : Type*} [CommRing R] {E E' : Type*} [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E'] {W V : ℤ → Type*} [∀ n, AddCommGroup (W n)]
  [∀ n, Module R (W n)] [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)] {d : ℤ}
  (b : ∀ n, E →ₗ[R] W n →ₗ[R] W (n + d))
  (hb : ∀ n v w (x : W n), b (n + d) v (b n w x) = b (n + d) w (b n v x))
  (b' : ∀ n, E' →ₗ[R] V n →ₗ[R] V (n + d))
  (hb' : ∀ n v w (x : V n), b' (n + d) v (b' n w x) = b' (n + d) w (b' n v x))

/-- Let $W_n \cong V_n$ be isomorphisms under which the operators of elements $v_i \in E$ on
$\bigoplus_n W_n$ correspond to those of $w_i \in E'$ on $\bigoplus_n V_n$.  If $\bigoplus_n V_n$ is
finite over the polynomial ring whose variables act by the $w_i$, then $\bigoplus_n W_n$ is finite
over the one whose variables act by the $v_i$. -/
theorem finite_mvPolynomial_operatorEnd_of_linearEquiv {ι : Type*} (v : ι → E) (w : ι → E')
    (e : ∀ n, W n ≃ₗ[R] V n) (he : ∀ n i x, e (n + d) (b n (v i) x) = b' n (w i) (e n x))
    (h :
      letI := MvPolynomial.moduleOfCommute (fun i ↦ operatorEnd b' (w i))
        (fun i j ↦ commute_operatorEnd b' hb' (w i) (w j))
      Module.Finite (MvPolynomial ι R) (⨁ n, V n)) :
    letI := MvPolynomial.moduleOfCommute (fun i ↦ operatorEnd b (v i))
        (fun i j ↦ commute_operatorEnd b hb (v i) (v j))
    Module.Finite (MvPolynomial ι R) (⨁ n, W n) :=
  MvPolynomial.finite_moduleOfCommute_of_surjective _ _ _ _
    (DirectSum.lmap fun n ↦ (e n).symm.toLinearMap)
    (fun i ↦ DirectSum.lmap_homogeneousEnd d (fun n ↦ b' n (w i)) (fun n ↦ b n (v i)) _
      fun n u ↦ (e (n + d)).injective (by simp [he]))
    ((DirectSum.lmap_surjective _).2 fun n ↦ (e n).symm.surjective) h

end Finite

end SymmetricAlgebra
