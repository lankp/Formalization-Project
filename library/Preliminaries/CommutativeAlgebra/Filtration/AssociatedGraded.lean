/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Filtration/AssociatedGraded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Operations

/-!
# The associated graded ring and module of an ideal

Let `I` be an ideal of `A` and `M` an `A`-module.

## Main definitions

* `AssociatedGraded.power`, `AssociatedGraded.piece`: `I^n M` and `I^n M / I^(n+1) M`.
* `AssociatedGraded.mk`: the class of an element of `I^n M`.
* `AssociatedGraded.gradedRing`, `AssociatedGraded.gradedModule`: the sums of the `I^n / I^(n+1)`
  and of the `I^n M / I^(n+1) M`.
* `AssociatedGraded.homogeneousSMul`: the action of a class of degree `i` on one of degree `j`.
* `AssociatedGraded.gradedCommRing`, `AssociatedGraded.gradedModuleStructure`: the graded ring and
  the graded module.

## Main results

* `AssociatedGraded.smul_mem_power`: `I^i · I^j M ⊆ I^(i+j) M`.
* `AssociatedGraded.smul_eq_zero_of_mem`: `I` annihilates the classes.
* `AssociatedGraded.of_mul_of`, `AssociatedGraded.of_smul_of`: products of homogeneous classes.

## References

* [Stacks Project, Section 15.4](https://stacks.math.columbia.edu/tag/07VD), the paragraph
  preceding Lemma 07VF
-/

@[expose] public section

namespace AssociatedGraded

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The `n`th term `I^n M` of the `I`-adic filtration. -/
def power (I : Ideal A) (n : ℕ) : Submodule A M := I ^ n • ⊤

/-- For `M = A`, the term `I^n A` of the filtration is the ideal `I^n`. -/
@[simp]
theorem ring_power_eq (I : Ideal A) (n : ℕ) :
    power (M := A) I n = (I ^ n : Submodule A A) := by
  simp [power]

/-- Multiplying an element of `I^i` by an element of `I^j M` gives an element of
`I^(i+j) M`. -/
theorem smul_mem_power (I : Ideal A) {i j : ℕ} {a : A} {m : M}
    (ha : a ∈ power (M := A) I i) (hm : m ∈ power (M := M) I j) :
    a • m ∈ power (M := M) I (i + j) := by
  rw [ring_power_eq] at ha
  rw [power, pow_add, ← Ideal.smul_eq_mul, Submodule.smul_assoc]
  exact Submodule.smul_mem_smul ha hm

/-- The degree `n` part `I^n M/I^(n+1) M` of the associated graded module. -/
abbrev piece (I : Ideal A) (n : ℕ) : Type _ :=
  (power (M := M) I n) ⧸ (power (M := M) I (n + 1)).comap
    (Submodule.subtype (power (M := M) I n))

/-- The associated graded module as a direct sum of its homogeneous parts. -/
abbrev gradedModule (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M] :=
  DirectSum ℕ (fun n ↦ piece (M := M) I n)

/-- The associated graded ring as a direct sum of its homogeneous parts. -/
abbrev gradedRing (I : Ideal A) := gradedModule I A

/-- Scalar multiplication of homogeneous classes, from degrees `i` and `j` to `i+j`. -/
def homogeneousSMul (I : Ideal A) {i j : ℕ}
    (a : piece (M := A) I i) (m : piece (M := M) I j) :
    piece (M := M) I (i + j) :=
  Quotient.liftOn₂ a m
    (fun a m ↦ Submodule.Quotient.mk
      (⟨(a : A) • (m : M), smul_mem_power I a.property m.property⟩ :
        power (M := M) I (i + j)))
    (by
      intro a₁ m₁ a₂ m₂ ha hm
      have ha' : (a₁ : A) - (a₂ : A) ∈ power (M := A) I (i + 1) := by
        have h := (Submodule.Quotient.eq
          ((power (M := A) I (i + 1)).comap
            (Submodule.subtype (power (M := A) I i)))).mp (Quotient.sound ha)
        exact h
      have hm' : (m₁ : M) - (m₂ : M) ∈ power (M := M) I (j + 1) := by
        have h := (Submodule.Quotient.eq
          ((power (M := M) I (j + 1)).comap
            (Submodule.subtype (power (M := M) I j)))).mp (Quotient.sound hm)
        exact h
      rw [Submodule.Quotient.eq]
      change (a₁ : A) • (m₁ : M) - (a₂ : A) • (m₂ : M) ∈
        power (M := M) I (i + j + 1)
      rw [show (a₁ : A) • (m₁ : M) - (a₂ : A) • (m₂ : M) =
          ((a₁ : A) - (a₂ : A)) • (m₁ : M) +
            (a₂ : A) • ((m₁ : M) - (m₂ : M)) by
        simp [sub_smul, smul_sub]]
      apply Submodule.add_mem
      · simpa only [add_assoc, add_comm, add_left_comm] using
          (smul_mem_power I ha' m₁.property)
      · simpa only [add_assoc, add_comm, add_left_comm] using
          (smul_mem_power I a₂.property hm'))

/-- The canonical class of an element of `I^n M` in the degree `n` piece. -/
def mk (I : Ideal A) (n : ℕ) (m : power (M := M) I n) : piece (M := M) I n :=
  Submodule.Quotient.mk m

/-- An element of the ideal annihilates every homogeneous class. -/
theorem smul_eq_zero_of_mem (I : Ideal A) (n : ℕ) {a : A} (ha : a ∈ I)
    (x : piece (M := M) I n) : a • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    rw [← Submodule.Quotient.mk_smul]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change a • (z : M) ∈ power (M := M) I (n + 1)
    have h : a • (z : M) ∈ power (M := M) I (1 + n) :=
      smul_mem_power I (by simpa using ha) z.property
    rwa [Nat.add_comm 1 n] at h

/-- The product of the classes of `a ∈ I^i` and `m ∈ I^j M` is the class of `a • m` in degree
`i + j`. -/
@[simp]
theorem homogeneousSMul_mk (I : Ideal A) {i j : ℕ}
    (a : power (M := A) I i) (m : power (M := M) I j) :
    homogeneousSMul I (mk I i a) (mk I j m) =
      mk I (i + j) ⟨(a : A) • (m : M), smul_mem_power I a.property m.property⟩ :=
  rfl

/-- The product of homogeneous classes is additive in the ring class. -/
theorem homogeneousSMul_add_left (I : Ideal A) {i j : ℕ}
    (a b : piece (M := A) I i) (m : piece (M := M) I j) :
    homogeneousSMul I (a + b) m = homogeneousSMul I a m + homogeneousSMul I b m := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      induction m using Quotient.inductionOn with
      | _ m =>
        refine (Submodule.Quotient.eq _).2 ?_
        change ((a : A) + (b : A)) • (m : M) -
          ((a : A) • (m : M) + (b : A) • (m : M)) ∈ power (M := M) I (i + j + 1)
        simp [add_smul]

/-- A homogeneous ring class times the zero module class is zero. -/
theorem homogeneousSMul_zero_right (I : Ideal A) {i j : ℕ}
    (a : piece (M := A) I i) :
    homogeneousSMul I a (0 : piece (M := M) I j) = 0 := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change homogeneousSMul I (mk I i a) (mk I j 0) = 0
    rw [homogeneousSMul_mk]
    apply (Submodule.Quotient.mk_eq_zero _).2
    simp

/-- The zero ring class times a homogeneous module class is zero. -/
theorem homogeneousSMul_zero_left (I : Ideal A) {i j : ℕ}
    (m : piece (M := M) I j) :
    homogeneousSMul I (0 : piece (M := A) I i) m = 0 := by
  induction m using Quotient.inductionOn with
  | _ m =>
    change homogeneousSMul I (mk I i 0) (mk I j m) = 0
    rw [homogeneousSMul_mk]
    apply (Submodule.Quotient.mk_eq_zero _).2
    simp

/-- The product of homogeneous classes is additive in the module class. -/
theorem homogeneousSMul_add_right (I : Ideal A) {i j : ℕ}
    (a : piece (M := A) I i) (m₁ m₂ : piece (M := M) I j) :
    homogeneousSMul I a (m₁ + m₂) =
      homogeneousSMul I a m₁ + homogeneousSMul I a m₂ := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction m₁ using Quotient.inductionOn with
    | _ m₁ =>
      induction m₂ using Quotient.inductionOn with
      | _ m₂ =>
        refine (Submodule.Quotient.eq _).2 ?_
        change (a : A) • ((m₁ : M) + (m₂ : M)) -
          ((a : A) • (m₁ : M) + (a : A) • (m₂ : M)) ∈ power (M := M) I (i + j + 1)
        simp [smul_add]

/-- The quotient product is biadditive in each pair of degrees. -/
instance gradedNonUnitalNonAssocRing (I : Ideal A) :
    DirectSum.GNonUnitalNonAssocSemiring (fun n ↦ piece (M := A) I n) where
  mul := homogeneousSMul I
  mul_zero := homogeneousSMul_zero_right I
  zero_mul := homogeneousSMul_zero_left I
  mul_add := homogeneousSMul_add_right I
  add_mul := homogeneousSMul_add_left I

/-- The class of `1` in degree zero. -/
instance gradedGOne (I : Ideal A) :
    GradedMonoid.GOne (fun n ↦ piece (M := A) I n) where
  one := mk I 0 ⟨1, by simp [power]⟩

/-- The degree-indexed scalar action of the associated graded ring on the associated
graded module. -/
instance gradedSMul (I : Ideal A) :
    GradedMonoid.GSMul (fun n ↦ piece (M := A) I n) (fun n ↦ piece (M := M) I n) where
  smul := homogeneousSMul I

private theorem cast_mk (I : Ideal A) {i j : ℕ} (h : i = j)
    (a : power (M := M) I i) (b : power (M := M) I j)
    (hab : (a : M) = (b : M)) :
    cast (congrArg (piece (M := M) I) h) (mk I i a) = mk I j b := by
  subst j
  have : a = b := Subtype.ext hab
  subst b
  rfl

private theorem homogeneousSMul_one (I : Ideal A) {j : ℕ}
    (m : piece (M := M) I j) :
    cast (congrArg (piece (M := M) I) (zero_add j))
      (homogeneousSMul I (GradedMonoid.GOne.one : piece (M := A) I 0) m) = m := by
  induction m using Quotient.inductionOn with
  | _ m =>
    exact cast_mk I (zero_add j) _ m (by simp)

private theorem homogeneousSMul_one_right (I : Ideal A) {i : ℕ}
    (a : piece (M := A) I i) :
    cast (congrArg (piece (M := A) I) (add_zero i))
      (homogeneousSMul I a (GradedMonoid.GOne.one : piece (M := A) I 0)) = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    exact cast_mk I (add_zero i) _ a (by simp)

private theorem homogeneousSMul_assoc (I : Ideal A) {i j k : ℕ}
    (a : piece (M := A) I i) (b : piece (M := A) I j)
    (m : piece (M := M) I k) :
    cast (congrArg (piece (M := M) I) (add_assoc i j k))
      (homogeneousSMul I (homogeneousSMul I a b) m) =
        homogeneousSMul I a (homogeneousSMul I b m) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      induction m using Quotient.inductionOn with
      | _ m =>
        exact cast_mk I (add_assoc i j k) _ _ (by simp [mul_smul])

private theorem homogeneousSMul_comm (I : Ideal A) {i j : ℕ}
    (a : piece (M := A) I i) (b : piece (M := A) I j) :
    cast (congrArg (piece (M := A) I) (add_comm i j))
      (homogeneousSMul I a b) = homogeneousSMul I b a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      exact cast_mk I (add_comm i j) _ _ (by simp [mul_comm])

/-- The associated graded ring of the powers of an ideal. -/
instance gradedCommRing (I : Ideal A) :
    DirectSum.GCommRing (fun n ↦ piece (M := A) I n) where
  one_mul := by
    intro a
    exact Sigma.ext (zero_add _) (heq_of_cast_eq _ (homogeneousSMul_one I a.2))
  mul_one := by
    intro a
    exact Sigma.ext (add_zero _) (heq_of_cast_eq _ (homogeneousSMul_one_right I a.2))
  mul_assoc := by
    intro a b c
    exact Sigma.ext (add_assoc _ _ _) (heq_of_cast_eq _ (homogeneousSMul_assoc I a.2 b.2 c.2))
  mul_comm := by
    intro a b
    exact Sigma.ext (add_comm _ _) (heq_of_cast_eq _ (homogeneousSMul_comm I a.2 b.2))
  natCast n := mk I 0 ⟨(n : A), by simp [power]⟩
  natCast_zero := by
    apply (Submodule.Quotient.mk_eq_zero _).2
    simp
  natCast_succ n := by
    apply (Submodule.Quotient.eq _).2
    change ((n + 1 : ℕ) : A) - ((n : A) + 1) ∈ power (M := A) I 1
    simp
  intCast n := mk I 0 ⟨(n : A), by simp [power]⟩
  intCast_ofNat n := by
    apply (Submodule.Quotient.eq _).2
    change ((n : ℤ) : A) - (n : A) ∈ power (M := A) I 1
    simp
  intCast_negSucc_ofNat n := by
    apply (Submodule.Quotient.eq _).2
    change ((Int.negSucc n : ℤ) : A) - -(↑(n + 1 : ℕ) : A) ∈ power (M := A) I 1
    simp

/-- The scalar action of the associated graded ring on the associated graded module. -/
instance gradedModuleStructure (I : Ideal A) :
    DirectSum.Gmodule (fun n ↦ piece (M := A) I n)
      (fun n ↦ piece (M := M) I n) where
  one_smul := by
    rintro ⟨j, m⟩
    exact Sigma.ext (zero_add j)
      (heq_of_cast_eq (congrArg (piece (M := M) I) (zero_add j))
        (homogeneousSMul_one I m))
  mul_smul := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, m⟩
    exact Sigma.ext (add_assoc i j k)
      (heq_of_cast_eq (congrArg (piece (M := M) I) (add_assoc i j k))
        (homogeneousSMul_assoc I a b m))
  smul_add := homogeneousSMul_add_right I
  smul_zero := homogeneousSMul_zero_right I
  add_smul := homogeneousSMul_add_left I
  zero_smul := homogeneousSMul_zero_left I

/-- Multiplication of homogeneous classes inside the associated graded ring. -/
theorem of_mul_of (I : Ideal A) {i j : ℕ}
    (a : piece (M := A) I i) (b : piece (M := A) I j) :
    DirectSum.of (fun n ↦ piece (M := A) I n) i a *
      DirectSum.of (fun n ↦ piece (M := A) I n) j b =
        DirectSum.of (fun n ↦ piece (M := A) I n) (i + j)
          (homogeneousSMul I a b) :=
  DirectSum.of_mul_of a b

end AssociatedGraded
