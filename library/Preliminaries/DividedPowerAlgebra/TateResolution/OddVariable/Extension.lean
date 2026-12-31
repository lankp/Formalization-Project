/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/OddVariable/Extension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic

/-!
# Adjoining an odd divided power variable

For a graded algebra $A$ and a degree $d$, the algebra $A\langle T \rangle = A \oplus AT$ has
$T^2 = 0$ and $T a = (-1)^{d m} a T$ for $a$ of degree $m$. It is the trivial square-zero
extension by $A$ with the right action twisted by the sign, and $T$ has degree $d$. It is strictly
graded-commutative if $A$ is.

## Main definitions

* `DividedPowers.TateResolution.signRingEquiv`: the automorphism $a \mapsto (-1)^{d m} a$ for $a$
  of degree $m$.
* `DividedPowers.TateResolution.OddVariableExtension`: the algebra $A\langle T \rangle$.
* `DividedPowers.TateResolution.OddVariableExtension.grade`: its homogeneous pieces.
* `DividedPowers.TateResolution.OddVariableExtension.coefficients`: the pair of coefficients of an
  element.

## Main results

* `DividedPowers.TateResolution.OddVariableExtension.generator_mul_inclusion`: the commutation rule.
* `DividedPowers.TateResolution.OddVariableExtension.instGradedAlgebra`: the grading.
* `DividedPowers.TateResolution.OddVariableExtension.instIsStrictlyGradedComm`: strict graded
  commutativity.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

section Extension

open scoped RightActions DirectSum

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- Multiplication by the grading sign on one homogeneous component. -/
def signComponent (Aᵢ : ℕ → Submodule R A) (d m : ℕ) : Aᵢ m →+ A where
  toFun x := (-1 : R) ^ (d * m) • (x : A)
  map_zero' := by simp
  map_add' := by simp [smul_add]

/-- The grading-sign components send the unit of the graded monoid to `1`. -/
theorem signComponent_one (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d : ℕ) :
    signComponent Aᵢ d 0
      (@GradedMonoid.GOne.one ℕ (fun m ↦ Aᵢ m) _ _) = 1 := by
  change (-1 : R) ^ (d * 0) • (1 : A) = 1
  simp

/-- The grading-sign components are multiplicative on homogeneous elements. -/
theorem signComponent_mul (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d : ℕ) {i j : ℕ} (x : Aᵢ i) (y : Aᵢ j) :
    signComponent Aᵢ d (i + j)
        (@GradedMonoid.GMul.mul ℕ (fun m ↦ Aᵢ m) _ _ i j x y) =
      signComponent Aᵢ d i x * signComponent Aᵢ d j y := by
  change (-1 : R) ^ (d * (i + j)) • ((x : A) * (y : A)) =
    ((-1 : R) ^ (d * i) • (x : A)) * ((-1 : R) ^ (d * j) • (y : A))
  simp only [Nat.mul_add, pow_add]; rw [smul_mul_smul]

/-- The grading-sign endomorphism of a graded algebra.  On degree `m` it is multiplication by
`(-1)^(d*m)`. -/
noncomputable def signRingHom (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d : ℕ) : A →+* A :=
  (DirectSum.toSemiring
    (signComponent Aᵢ d)
    (signComponent_one Aᵢ d)
    (signComponent_mul Aᵢ d)) |>.comp (DirectSum.decomposeRingEquiv Aᵢ).toRingHom

/-- On a homogeneous element of degree `m`, the grading sign is multiplication by
`(-1) ^ (d * m)`. -/
theorem signRingHom_of_mem (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d m : ℕ)
    {a : A} (ha : a ∈ Aᵢ m) :
    signRingHom Aᵢ d a = (-1 : R) ^ (d * m) • a := by
  change (DirectSum.toSemiring (signComponent Aᵢ d) (signComponent_one Aᵢ d)
      (signComponent_mul Aᵢ d))
      ((DirectSum.decomposeRingEquiv Aᵢ) a) = _
  rw [show DirectSum.decomposeRingEquiv Aᵢ a = DirectSum.decompose Aᵢ a from rfl,
    DirectSum.decompose_of_mem Aᵢ ha]
  exact DirectSum.toSemiring_of ..

/-- Applying the grading sign twice is the identity. -/
theorem signRingHom_involutive (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ) :
    Function.Involutive (signRingHom Aᵢ d) := by
  classical
  intro a
  rw [← DirectSum.sum_support_decompose Aᵢ a]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  let x := DirectSum.decompose Aᵢ a m
  have hx : (x : A) ∈ Aᵢ m := x.property
  rw [signRingHom_of_mem Aᵢ d m hx,
    signRingHom_of_mem Aᵢ d m ((Aᵢ m).smul_mem _ hx)]
  rw [smul_smul]
  have hs : (-1 : R) ^ (d * m) * (-1 : R) ^ (d * m) = 1 := by
    rw [← pow_two, ← pow_mul]; simp
  rw [hs, one_smul]

/-- The grading sign as an involutive ring automorphism. -/
noncomputable def signRingEquiv (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ) :
    A ≃+* A :=
  { signRingHom Aᵢ d with
    invFun := signRingHom Aᵢ d
    left_inv := signRingHom_involutive Aᵢ d
    right_inv := signRingHom_involutive Aᵢ d }

/-- On a homogeneous element of degree `m`, the grading-sign automorphism is multiplication by
`(-1) ^ (d * m)`. -/
theorem signRingEquiv_of_mem (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d m : ℕ) {a : A} (ha : a ∈ Aᵢ m) :
    signRingEquiv Aᵢ d a = (-1 : R) ^ (d * m) • a :=
  signRingHom_of_mem Aᵢ d m ha

/-- The grading-sign automorphism fixes the image of `R`. -/
@[simp]
theorem signRingEquiv_algebraMap (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d : ℕ) (r : R) :
    signRingEquiv Aᵢ d (algebraMap R A r) = algebraMap R A r := by
  rw [signRingEquiv_of_mem Aᵢ d 0 (SetLike.algebraMap_mem_graded Aᵢ r)]; simp

/-- The second copy of `A`, with its right action twisted by the grading sign. -/
def TwistedModule (_Aᵢ : ℕ → Submodule R A) (_d : ℕ) := A

namespace TwistedModule

/-- The additive group structure of `TwistedModule Aᵢ d` is that of `A`. -/
instance (Aᵢ : ℕ → Submodule R A) (d : ℕ) : AddCommGroup (TwistedModule Aᵢ d) :=
  inferInstanceAs (AddCommGroup A)

/-- The `R`-module structure of `TwistedModule Aᵢ d` is that of `A`. -/
instance (Aᵢ : ℕ → Submodule R A) (d : ℕ) : Module R (TwistedModule Aᵢ d) :=
  inferInstanceAs (Module R A)

/-- The left `A`-module structure of `TwistedModule Aᵢ d` is left multiplication in `A`. -/
instance (Aᵢ : ℕ → Submodule R A) (d : ℕ) : Module A (TwistedModule Aᵢ d) :=
  inferInstanceAs (Module A A)

/-- The right action of `A` on `TwistedModule Aᵢ d`: `a` acts by right multiplication by
`signRingEquiv Aᵢ d a`. -/
noncomputable instance (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ) :
    Module Aᵐᵒᵖ (TwistedModule Aᵢ d) :=
  Module.compHom A (RingEquiv.op (signRingEquiv Aᵢ d)).toRingHom

/-- The left action of `A` and the twisted right action of `A` on `TwistedModule Aᵢ d` commute. -/
noncomputable instance (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ) :
    SMulCommClass A Aᵐᵒᵖ (TwistedModule Aᵢ d) where
  smul_comm a b x := by
    change a * ((show A from x) * signRingEquiv Aᵢ d b.unop) =
      (a * (show A from x)) * signRingEquiv Aᵢ d b.unop
    rw [mul_assoc]

/-- The twisted right action is `x <• a = x * signRingEquiv Aᵢ d a`. -/
@[simp]
theorem op_smul (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ)
    (x : TwistedModule Aᵢ d) (a : A) :
    x <• a = (show A from x) * signRingEquiv Aᵢ d a := rfl

/-- The left action of `A` on `TwistedModule Aᵢ d` is multiplication in `A`. -/
@[simp]
theorem smul_eq_mul (Aᵢ : ℕ → Submodule R A) (d : ℕ) (a : A)
    (x : TwistedModule Aᵢ d) : a • x = a * (show A from x) := rfl

end TwistedModule

/-- The odd-variable extension `A⟨T⟩`.  Its elements are pairs `(a, b)`, written
mathematically as `a + bT`. -/
@[stacks 09PH "odd_variable_extension"]
abbrev OddVariableExtension (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ) :=
  TrivSqZeroExt A (TwistedModule Aᵢ d)

namespace OddVariableExtension

attribute [local implicit_reducible] TwistedModule

/-- The canonical inclusion of the original algebra into its odd-variable extension. -/
noncomputable def inclusion (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ) :
    A →+* OddVariableExtension Aᵢ d :=
  TrivSqZeroExt.inlHom A (TwistedModule Aᵢ d)

/-- The `R`-algebra structure on `OddVariableExtension Aᵢ d`, whose structure map is the composite
of `algebraMap R A` with `inclusion Aᵢ d`. -/
noncomputable instance (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ) :
    Algebra R (OddVariableExtension Aᵢ d) where
  algebraMap := (inclusion Aᵢ d).comp (algebraMap R A)
  smul := (· • ·)
  commutes' r x := by
    apply TrivSqZeroExt.ext
    · change algebraMap R A r * x.fst = x.fst * algebraMap R A r
      exact Algebra.commutes _ _
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul]
      simp only [inclusion, RingHom.comp_apply, TrivSqZeroExt.inlHom_apply,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero,
        add_zero, zero_add]
      change algebraMap R A r * (show A from x.snd) =
        (show A from x.snd) * signRingEquiv Aᵢ d (algebraMap R A r)
      rw [signRingEquiv_algebraMap, Algebra.commutes]
  smul_def' r x := by
    change (r • x.fst, r • x.snd) =
      ((inclusion Aᵢ d).comp (algebraMap R A)) r * x
    apply TrivSqZeroExt.ext
    · change r • x.fst = algebraMap R A r * x.fst
      exact Algebra.smul_def _ _
    · rw [TrivSqZeroExt.snd_mul]
      simp only [inclusion, RingHom.comp_apply, TrivSqZeroExt.inlHom_apply,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero]
      change r • (show A from x.snd) = algebraMap R A r * (show A from x.snd)
      exact Algebra.smul_def _ _

/-- The adjoined variable. -/
noncomputable def generator (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ) :
    OddVariableExtension Aᵢ d :=
  TrivSqZeroExt.inr (show TwistedModule Aᵢ d from (1 : A))

/-- The coefficient of `T` in degree `m`; it is zero below degree `d`. -/
def shiftedGrade (Aᵢ : ℕ → Submodule R A) (d m : ℕ) :
    Submodule R (TwistedModule Aᵢ d) :=
  if d ≤ m then Aᵢ (m - d) else ⊥

/-- The degree-`m` piece `A_m ⊕ A_{m-d}T` of the odd-variable extension. -/
@[stacks 09PH "odd_variable_extension"]
def grade (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d m : ℕ) :
    Submodule R (OddVariableExtension Aᵢ d) where
  carrier := {x | x.fst ∈ Aᵢ m ∧ x.snd ∈ shiftedGrade Aᵢ d m}
  zero_mem' := ⟨(Aᵢ m).zero_mem, (shiftedGrade Aᵢ d m).zero_mem⟩
  add_mem' := fun hx hy ↦
    ⟨(Aᵢ m).add_mem hx.1 hy.1, (shiftedGrade Aᵢ d m).add_mem hx.2 hy.2⟩
  smul_mem' := fun r _ hx ↦
    ⟨(Aᵢ m).smul_mem r hx.1, (shiftedGrade Aᵢ d m).smul_mem r hx.2⟩

/-- An element `a + bT` has degree `m` exactly when `a ∈ Aᵢ m` and `b ∈ Aᵢ (m - d)`, with `b = 0`
when `m < d`. -/
@[simp]
theorem mem_grade_iff (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d m : ℕ) (x : OddVariableExtension Aᵢ d) :
    x ∈ grade Aᵢ d m ↔
      x.fst ∈ Aᵢ m ∧ (show A from x.snd) ∈ (if d ≤ m then Aᵢ (m - d) else ⊥) := Iff.rfl

/-- A homogeneous element of `A` remains homogeneous of the same degree in the extension. -/
theorem inclusion_mem_grade (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d m : ℕ) {a : A} (ha : a ∈ Aᵢ m) :
    inclusion Aᵢ d a ∈ grade Aᵢ d m := by
  simp [inclusion, grade, shiftedGrade, ha]

/-- The adjoined variable is homogeneous of degree `d`. -/
theorem generator_mem_grade (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d : ℕ) : generator Aᵢ d ∈ grade Aᵢ d d := by
  rw [mem_grade_iff]; simp only [generator, ite_eq_left le_rfl, Nat.sub_self]
  change (0 : A) ∈ Aᵢ d ∧ (1 : A) ∈ Aᵢ 0
  exact ⟨(Aᵢ d).zero_mem, SetLike.one_mem_graded Aᵢ⟩

/-- The Koszul commutation rule for the adjoined variable and a homogeneous coefficient. -/
theorem generator_mul_inclusion (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d m : ℕ) {a : A} (ha : a ∈ Aᵢ m) :
    generator Aᵢ d * inclusion Aᵢ d a =
      (-1 : R) ^ (d * m) • (inclusion Aᵢ d a * generator Aᵢ d) := by
  rw [show generator Aᵢ d = TrivSqZeroExt.inr
      (show TwistedModule Aᵢ d from (1 : A)) from rfl,
    show inclusion Aᵢ d a = TrivSqZeroExt.inl a from rfl,
    TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inl_mul_inr]
  apply TrivSqZeroExt.ext
  · simp
  · rw [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr,
      TwistedModule.op_smul, TwistedModule.smul_eq_mul, one_mul, mul_one]
    change signRingEquiv Aᵢ d a = (-1 : R) ^ (d * m) • a
    exact signRingEquiv_of_mem Aᵢ d m ha

variable (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ)

/-- The canonical inclusion as an algebra homomorphism. -/
@[implicit_reducible]
noncomputable def inclusionAlgHom : A →ₐ[R] OddVariableExtension Aᵢ d :=
  { inclusion Aᵢ d with commutes' := fun _ ↦ rfl }

/-- `inclusionAlgHom Aᵢ d` agrees with `inclusion Aᵢ d`. -/
@[simp]
theorem inclusionAlgHom_apply (a : A) :
    inclusionAlgHom Aᵢ d a = inclusion Aᵢ d a := rfl

/-- Multiplication in coefficient coordinates. -/
theorem mul_snd (x y : OddVariableExtension Aᵢ d) :
    (show A from (x * y).snd) =
      x.fst * (show A from y.snd) + (show A from x.snd) * signRingEquiv Aᵢ d y.fst := rfl

/-- Every element has its canonical expression `a + bT`. -/
theorem inclusion_fst_add_inclusion_snd_mul_generator (x : OddVariableExtension Aᵢ d) :
    inclusion Aᵢ d x.fst + inclusion Aᵢ d x.snd * generator Aᵢ d = x := by
  apply TrivSqZeroExt.ext
  · change x.fst + (show A from x.snd) * 0 = x.fst; simp
  · change 0 + ((show A from x.snd) * 1 + 0 * signRingEquiv Aᵢ d 0) = x.snd; simp

/-- The coefficient of the variable is homogeneous in the shifted degree. -/
theorem inr_mem_grade {m : ℕ} {a : A} (ha : a ∈ Aᵢ m) :
    TrivSqZeroExt.inr (show TwistedModule Aᵢ d from a) ∈ grade Aᵢ d (m + d) := by
  rw [mem_grade_iff]
  change (0 : A) ∈ Aᵢ (m + d) ∧ a ∈ (if d ≤ m + d then Aᵢ (m + d - d) else ⊥)
  simp [ha]

/-- The coefficient of `T` in a degree-`m` element lies in `Aᵢ (m - d)` once `d ≤ m`. -/
private theorem snd_mem_of_mem_grade {m : ℕ} {x : OddVariableExtension Aᵢ d}
    (hx : x ∈ grade Aᵢ d m) (h : d ≤ m) : (show A from x.snd) ∈ Aᵢ (m - d) := by
  simpa [h] using ((mem_grade_iff Aᵢ d m x).mp hx).2

/-- The coefficient of `T` in a degree-`m` element vanishes when `m < d`. -/
private theorem snd_eq_zero_of_mem_grade {m : ℕ} {x : OddVariableExtension Aᵢ d}
    (hx : x ∈ grade Aᵢ d m) (h : ¬ d ≤ m) : (show A from x.snd) = 0 := by
  simpa [h] using ((mem_grade_iff Aᵢ d m x).mp hx).2

/-- The inclusion on a homogeneous component. -/
abbrev leftComponent (m : ℕ) : Aᵢ m →+ grade Aᵢ d m where
  toFun a := ⟨TrivSqZeroExt.inl a, inclusion_mem_grade Aᵢ d m a.property⟩
  map_zero' := Subtype.ext (TrivSqZeroExt.inl_zero _)
  map_add' _ _ := Subtype.ext (TrivSqZeroExt.inl_add _ _ _)

/-- Multiplication by the variable on a homogeneous component. -/
abbrev rightComponent (m : ℕ) : Aᵢ m →+ grade Aᵢ d (m + d) where
  toFun a := ⟨TrivSqZeroExt.inr (show TwistedModule Aᵢ d from (a : A)),
    inr_mem_grade Aᵢ d a.property⟩
  map_zero' := Subtype.ext (TrivSqZeroExt.inr_zero _)
  map_add' _ _ := Subtype.ext (TrivSqZeroExt.inr_add _ _ _)

/-- Decompose the constant coefficient in the extension grading. -/
noncomputable def decomposeLeft :
    A →+ ⨁ m, grade Aᵢ d m :=
  (DirectSum.toAddMonoid fun m ↦
    (DirectSum.of _ m).comp (leftComponent Aᵢ d m)).comp
      (DirectSum.decomposeAddEquiv Aᵢ).toAddMonoidHom

/-- Decompose the variable coefficient in the extension grading. -/
noncomputable def decomposeRight :
    A →+ ⨁ m, grade Aᵢ d m :=
  (DirectSum.toAddMonoid fun m ↦
    (DirectSum.of _ (m + d)).comp (rightComponent Aᵢ d m)).comp
      (DirectSum.decomposeAddEquiv Aᵢ).toAddMonoidHom

/-- `decomposeLeft` sends a homogeneous element of degree `m` to its degree-`m` component. -/
theorem decomposeLeft_of_mem {m : ℕ} {a : A} (ha : a ∈ Aᵢ m) :
    decomposeLeft Aᵢ d a = DirectSum.of _ m (leftComponent Aᵢ d m ⟨a, ha⟩) := by
  change DirectSum.toAddMonoid _ (DirectSum.decompose Aᵢ a) = _
  rw [DirectSum.decompose_of_mem Aᵢ ha]
  exact DirectSum.toAddMonoid_of ..

/-- `decomposeRight` sends a homogeneous element `a` of degree `m` to the degree-`(m + d)`
component `a T`. -/
theorem decomposeRight_of_mem {m : ℕ} {a : A} (ha : a ∈ Aᵢ m) :
    decomposeRight Aᵢ d a =
      DirectSum.of _ (m + d) (rightComponent Aᵢ d m ⟨a, ha⟩) := by
  change DirectSum.toAddMonoid _ (DirectSum.decompose Aᵢ a) = _
  rw [DirectSum.decompose_of_mem Aᵢ ha]
  exact DirectSum.toAddMonoid_of ..

private theorem recompose_left (a : A) :
    DirectSum.coeAddMonoidHom (grade Aᵢ d) (decomposeLeft Aᵢ d a) =
      TrivSqZeroExt.inl a := by
  induction a using DirectSum.Decomposition.inductionOn Aᵢ with
  | zero => simp
  | homogeneous a =>
    rw [decomposeLeft_of_mem Aᵢ d a.property]
    exact DirectSum.coeAddMonoidHom_of ..
  | add a b ha hb => simp [ha, hb]

private theorem recompose_right (a : A) :
    DirectSum.coeAddMonoidHom (grade Aᵢ d) (decomposeRight Aᵢ d a) =
      TrivSqZeroExt.inr (show TwistedModule Aᵢ d from a) := by
  induction a using DirectSum.Decomposition.inductionOn Aᵢ with
  | zero =>
    rw [map_zero, map_zero]
    exact (TrivSqZeroExt.inr_zero A).symm
  | homogeneous a =>
    rw [decomposeRight_of_mem Aᵢ d a.property]
    exact DirectSum.coeAddMonoidHom_of ..
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
    exact (TrivSqZeroExt.inr_add A (show TwistedModule Aᵢ d from a)
      (show TwistedModule Aᵢ d from b)).symm

/-- The homogeneous decomposition, obtained by decomposing both coefficients. -/
noncomputable def decompositionMap :
    OddVariableExtension Aᵢ d →+ ⨁ m, grade Aᵢ d m where
  toFun x := decomposeLeft Aᵢ d x.fst + decomposeRight Aᵢ d x.snd
  map_zero' := by
    change decomposeLeft Aᵢ d (0 : A) + decomposeRight Aᵢ d (0 : A) = 0; simp
  map_add' x y := by
    change decomposeLeft Aᵢ d (x.fst + y.fst) +
      decomposeRight Aᵢ d ((show A from x.snd) + (show A from y.snd)) = _
    simp [add_add_add_comm]

/-- The decomposition map sends a homogeneous element of degree `m` to its degree-`m` component. -/
@[simp]
theorem decompositionMap_coe {m : ℕ} (x : grade Aᵢ d m) :
    decompositionMap Aᵢ d x = DirectSum.of _ m x := by
  change decomposeLeft Aᵢ d x.val.fst + decomposeRight Aᵢ d x.val.snd = _
  rw [decomposeLeft_of_mem Aᵢ d x.property.1]
  by_cases h : d ≤ m
  · have hy := snd_mem_of_mem_grade Aᵢ d x.property h
    rw [decomposeRight_of_mem Aᵢ d hy]
    generalize he : m - d = n at *
    have hm : m = n + d := by lia
    subst m
    rw [← map_add]
    congr 1
    apply Subtype.ext
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x.val
  · have hy := snd_eq_zero_of_mem_grade Aᵢ d x.property h
    have hy' : decomposeRight Aᵢ d x.val.snd = 0 :=
      (congrArg (decomposeRight Aᵢ d) hy).trans (map_zero _)
    rw [hy', add_zero]
    congr 1
    apply Subtype.ext
    exact TrivSqZeroExt.ext rfl hy.symm

/-- The internal direct-sum decomposition of the underlying module. -/
noncomputable instance gradeDecomposition : DirectSum.Decomposition (grade Aᵢ d) :=
  DirectSum.Decomposition.ofAddHom (grade Aᵢ d) (decompositionMap Aᵢ d)
    (by
      apply AddMonoidHom.ext
      intro x
      change DirectSum.coeAddMonoidHom (grade Aᵢ d)
        (decomposeLeft Aᵢ d x.fst + decomposeRight Aᵢ d x.snd) = x
      rw [map_add, recompose_left, recompose_right]
      exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x)
    (by
      apply DirectSum.addHom_ext
      intro m x
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.id_apply]
      exact decompositionMap_coe Aᵢ d x)

/-- Multiplication respects the degree on the extension. -/
theorem mul_mem_grade {i j : ℕ} {x y : OddVariableExtension Aᵢ d}
    (hx : x ∈ grade Aᵢ d i) (hy : y ∈ grade Aᵢ d j) :
    x * y ∈ grade Aᵢ d (i + j) := by
  rw [mem_grade_iff]
  refine ⟨SetLike.mul_mem_graded hx.1 hy.1, ?_⟩
  change x.fst * (show A from y.snd) +
    (show A from x.snd) * signRingEquiv Aᵢ d y.fst ∈ _
  apply Submodule.add_mem
  · by_cases h : d ≤ j
    · have hy' := snd_mem_of_mem_grade Aᵢ d hy h
      have hij : d ≤ i + j := by lia
      simpa [hij, show i + j - d = i + (j - d) by lia] using
        SetLike.mul_mem_graded hx.1 hy'
    · simp [snd_eq_zero_of_mem_grade Aᵢ d hy h]
  · by_cases h : d ≤ i
    · have hx' := snd_mem_of_mem_grade Aᵢ d hx h
      have hij : d ≤ i + j := by lia
      rw [signRingEquiv_of_mem Aᵢ d j hy.1]
      simpa [hij, show i + j - d = i - d + j by lia] using
        SetLike.mul_mem_graded hx' ((Aᵢ j).smul_mem ((-1 : R) ^ (d * j)) hy.1)
    · simp [snd_eq_zero_of_mem_grade Aᵢ d hx h]

/-- The unit has degree zero and multiplication adds degrees. -/
instance instGradedMonoid : SetLike.GradedMonoid (grade Aᵢ d) where
  one_mem := by
    change (1 : A) ∈ Aᵢ 0 ∧ (0 : TwistedModule Aᵢ d) ∈ shiftedGrade Aᵢ d 0
    exact ⟨SetLike.one_mem_graded Aᵢ, Submodule.zero_mem _⟩
  mul_mem := fun _ _ _ _ hx hy ↦ mul_mem_grade Aᵢ d hx hy

/-- The homogeneous pieces give an internal grading of the extension. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (grade Aᵢ d) :=
  { gradeDecomposition Aᵢ d, instGradedMonoid Aᵢ d with }

/-- The two coefficients identify the underlying module with `A ⊕ A`. -/
@[implicit_reducible]
def coefficients : OddVariableExtension Aᵢ d ≃ₗ[R] A × A where
  toFun x := (x.fst, x.snd)
  invFun x := (x.1, x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficients of `inclusion Aᵢ d a` are `(a, 0)`. -/
@[simp]
theorem coefficients_inclusion (a : A) :
    coefficients Aᵢ d (inclusion Aᵢ d a) = (a, 0) := rfl

/-- The coefficients of the adjoined variable are `(0, 1)`. -/
@[simp]
theorem coefficients_generator :
    coefficients Aᵢ d (generator Aᵢ d) = (0, 1) := rfl

/-- The multiplication formula in the ordinary coefficient module. -/
@[simp]
theorem coefficients_mul (x y : OddVariableExtension Aᵢ d) :
    coefficients Aᵢ d (x * y) =
      ((coefficients Aᵢ d x).1 * (coefficients Aᵢ d y).1,
        (coefficients Aᵢ d x).1 * (coefficients Aᵢ d y).2 +
          (coefficients Aᵢ d x).2 * signRingEquiv Aᵢ d (coefficients Aᵢ d y).1) := rfl

/-- The coefficients of $a + bT$ are $a$ and $b$. -/
theorem coefficients_inclusion_add_mul_generator (a b : A) :
    coefficients Aᵢ d (inclusion Aᵢ d a + inclusion Aᵢ d b * generator Aᵢ d) = (a, b) := by
  simp

/-- The grading can be read directly from the two coefficients. -/
theorem mem_grade_coefficients_iff (m : ℕ) (x : OddVariableExtension Aᵢ d) :
    x ∈ grade Aᵢ d m ↔ (coefficients Aᵢ d x).1 ∈ Aᵢ m ∧
      (coefficients Aᵢ d x).2 ∈ (if d ≤ m then Aᵢ (m - d) else ⊥) :=
  mem_grade_iff Aᵢ d m x

private theorem sign_shift (i j : ℕ) (h : d ≤ j) :
    (-1 : R) ^ (i * (j - d)) = (-1 : R) ^ (i * j) * (-1 : R) ^ (d * i) := by
  rw [← pow_add]
  have he : i * j + d * i = i * (j - d) + 2 * (d * i) := by
    calc
      i * j + d * i = i * ((j - d) + d) + d * i := by rw [Nat.sub_add_cancel h]
      _ = _ := by ring
  rw [he, pow_add, pow_mul]; simp

variable [IsStrictlyGradedComm Aᵢ]

private theorem fst_mul_snd_eq {i j : ℕ} {x y : OddVariableExtension Aᵢ d}
    (hx : x ∈ grade Aᵢ d i) (hy : y ∈ grade Aᵢ d j) :
    x.fst * (show A from y.snd) =
      (-1 : R) ^ (i * j) • ((show A from y.snd) * signRingEquiv Aᵢ d x.fst) := by
  by_cases h : d ≤ j
  · rw [signRingEquiv_of_mem Aᵢ d i hx.1, mul_smul_comm, smul_smul, ← sign_shift d i j h]
    exact IsStrictlyGradedComm.graded_comm hx.1 (snd_mem_of_mem_grade Aᵢ d hy h)
  · simp [snd_eq_zero_of_mem_grade Aᵢ d hy h]

private theorem snd_mul_sign_eq {i j : ℕ} {x y : OddVariableExtension Aᵢ d}
    (hx : x ∈ grade Aᵢ d i) (hy : y ∈ grade Aᵢ d j) :
    (show A from x.snd) * signRingEquiv Aᵢ d y.fst =
      (-1 : R) ^ (i * j) • (y.fst * (show A from x.snd)) := by
  by_cases h : d ≤ i
  · rw [signRingEquiv_of_mem Aᵢ d j hy.1, mul_smul_comm,
      IsStrictlyGradedComm.graded_comm (snd_mem_of_mem_grade Aᵢ d hx h) hy.1, smul_smul,
      ← pow_add, ← add_mul, Nat.add_sub_cancel' h]
  · simp [snd_eq_zero_of_mem_grade Aᵢ d hx h]

private theorem graded_comm_grade {i j : ℕ} {x y : OddVariableExtension Aᵢ d}
    (hx : x ∈ grade Aᵢ d i) (hy : y ∈ grade Aᵢ d j) : x * y = (-1 : R) ^ (i * j) • (y * x) := by
  apply (coefficients Aᵢ d).injective
  rw [map_smul, coefficients_mul, coefficients_mul]
  refine Prod.ext (IsStrictlyGradedComm.graded_comm hx.1 hy.1) ?_
  refine (congrArg₂ (· + ·) (fst_mul_snd_eq Aᵢ d hx hy) (snd_mul_sign_eq Aᵢ d hx hy)).trans ?_
  exact (smul_add _ _ _).symm.trans (congrArg _ (add_comm _ _))

private theorem odd_sq_zero_grade {k : ℕ} {x : OddVariableExtension Aᵢ d}
    (hx : x ∈ grade Aᵢ d (2 * k + 1)) : x ^ 2 = 0 := by
  apply (coefficients Aᵢ d).injective
  rw [pow_two, coefficients_mul, map_zero]
  refine Prod.ext ((pow_two x.fst).symm.trans (IsStrictlyGradedComm.odd_sq_zero hx.1)) ?_
  have hodd : Odd ((2 * k + 1) * (2 * k + 1)) :=
    (odd_two_mul_add_one k).mul (odd_two_mul_add_one k)
  have h := fst_mul_snd_eq Aᵢ d hx hx
  rw [hodd.neg_one_pow, neg_one_smul] at h
  exact (congrArg (· + _) h).trans (neg_add_cancel _)

/-- $A\langle T \rangle$ is strictly graded-commutative if $A$ is. -/
instance instIsStrictlyGradedComm : IsStrictlyGradedComm (grade Aᵢ d) where
  graded_comm := graded_comm_grade Aᵢ d
  odd_sq_zero := odd_sq_zero_grade Aᵢ d

end OddVariableExtension

end Extension

end DividedPowers.TateResolution
