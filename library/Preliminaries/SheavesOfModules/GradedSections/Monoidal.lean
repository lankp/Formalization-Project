/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSections/Monoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.SheavesOfModules.TensorPowers.Monoidal
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The graded ring of sections of the tensor powers of an object

## Main definitions

* `DCAG.GradedSections.powSections`: the degree-`n` piece of the section ring of `L`: the global
  sections of the `n`-th tensor power, read as morphisms out of the monoidal unit.
* `DCAG.GradedSections.mulMap`: multiplication by a section, as a morphism of tensor powers.
* `DCAG.GradedSections.mul`: the product of two sections.
* `DCAG.GradedSections.sectionRing`: the section ring `⨁_{n ≥ 0} (𝟙_ C ⟶ L ^⊗ n)`.

## Main results

* `DCAG.GradedSections.mulMap_zero`: multiplication by `s` on the `0`-th power is `s` itself.
* `DCAG.GradedSections.mulMap_succ`: multiplication by `s` on the `(m + 1)`-st power is
  multiplication by `s` on the `m`-th power, whiskered on the right by `L`.
* `DCAG.GradedSections.mulMap_add_succ`: `mulMap_succ` with the exponent in the shape the
  associativity induction produces.
* `DCAG.GradedSections.mul_def`: the product of `s` and `t` is `t` followed by multiplication by
  `s`.
* `DCAG.GradedSections.mulMap_id`: multiplication by the unit section is the transport along `0 + m
  = m`.
* `DCAG.GradedSections.mulMap_mul`: Associativity, in the form everything else follows from:
  multiplying by a product is multiplying by each factor in turn.
* `DCAG.GradedSections.mk_eq`: Reindexing a homogeneous element of the section ring along an
  equality of degrees.
* `DCAG.GradedSections.instGOne`: the unit of the graded section ring is the identity of the
  monoidal unit, in degree `0`.
* `DCAG.GradedSections.instGMul`: the graded multiplication on sections of tensor powers is `mul`.
* `DCAG.GradedSections.gMul_def`: the graded multiplication of `s` and `t` is `mul s t`.
* `DCAG.GradedSections.instGMonoid`: the tensor powers of `L` form a graded monoid under
  multiplication of sections.
* `DCAG.GradedSections.mulMap_zero_section`: multiplication by the zero section is zero.
* `DCAG.GradedSections.mulMap_add`: multiplication by a section is additive in that section.
* `DCAG.GradedSections.instGRing`: the section ring of `L` is a graded ring.
* `DCAG.GradedSections.instRing`: the section ring is a ring.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory DCAG.TensorPowers
open CategoryTheory.MonoidalCategory (tensorPow)

open scoped DirectSum

namespace DCAG.GradedSections

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Defs

attribute [local implicit_reducible] tensorPow

/-- The degree-`n` piece of the section ring of `L`: the global sections of the `n`-th tensor power,
read as morphisms out of the monoidal unit. -/
abbrev powSections (L : C) (n : ℕ) : Type v := 𝟙_ C ⟶ tensorPow L n

/-- Multiplication by a section, as a morphism of tensor powers. -/
def mulMap {L : C} {n : ℕ} (s : powSections L n) :
    (m : ℕ) → (tensorPow L m ⟶ tensorPow L (n + m))
  | 0 => s
  | m + 1 => mulMap s m ▷ L

/-- Multiplication by `s` on the `0`-th power is `s` itself. -/
@[simp]
theorem mulMap_zero {L : C} {n : ℕ} (s : powSections L n) : mulMap s 0 = s := rfl

/-- Multiplication by `s` on the `(m + 1)`-st power is multiplication by `s` on the `m`-th power,
whiskered on the right by `L`. -/
theorem mulMap_succ {L : C} {n : ℕ} (s : powSections L n) (m : ℕ) :
    mulMap s (m + 1) = mulMap s m ▷ L := rfl

/-- `mulMap_succ` with the exponent in the shape the associativity induction produces. -/
theorem mulMap_add_succ {L : C} {n : ℕ} (s : powSections L n) (m k : ℕ) :
    mulMap s (m + (k + 1)) = mulMap s (m + k) ▷ L := rfl

/-- The product of two sections. -/
def mul {L : C} {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    powSections L (n + m) :=
  t ≫ mulMap s m

/-- The product of `s` and `t` is `t` followed by multiplication by `s`. -/
theorem mul_def {L : C} {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    mul s t = t ≫ mulMap s m := rfl

/-- Multiplication by the unit section is the transport along `0 + m = m`. -/
theorem mulMap_id {L : C} (m : ℕ) :
    mulMap (𝟙 (𝟙_ C) : powSections L 0) m =
      eqToHom (congrArg (tensorPow L) (Nat.zero_add m).symm) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [mulMap_succ, ih, eqToHom_whiskerRight]

/-- Associativity, in the form everything else follows from: multiplying by a product is multiplying
by each factor in turn. -/
theorem mulMap_mul {L : C} {n m : ℕ} (s : powSections L n) (t : powSections L m) : ∀ k : ℕ,
    mulMap (mul s t) k =
      mulMap t k ≫ mulMap s (m + k) ≫
        eqToHom (congrArg (tensorPow L) (Nat.add_assoc n m k).symm)
  | 0 => by simp [mul_def]
  | k + 1 => by
      rw [mulMap_succ (mul s t) k, mulMap_mul s t k, mulMap_add_succ s m k, mulMap_succ t k,
        comp_whiskerRight, comp_whiskerRight, eqToHom_whiskerRight]

/-- Reindexing a homogeneous element of the section ring along an equality of degrees. -/
theorem mk_eq {L : C} {n m : ℕ} (h : n = m) (s : powSections L n) :
    (⟨n, s⟩ : GradedMonoid (powSections L)) =
      ⟨m, s ≫ eqToHom (congrArg (tensorPow L) h)⟩ := by
  subst h; simp

/-- The unit of the graded section ring is the identity of the monoidal unit, in degree `0`. -/
instance instGOne (L : C) : GradedMonoid.GOne (powSections L) := ⟨𝟙 (𝟙_ C)⟩

/-- The graded multiplication on sections of tensor powers is `mul`. -/
instance instGMul (L : C) : GradedMonoid.GMul (powSections L) := ⟨fun s t ↦ mul s t⟩

/-- The graded multiplication of `s` and `t` is `mul s t`. -/
theorem gMul_def {L : C} {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    GradedMonoid.GMul.mul s t = mul s t := rfl

/-- The tensor powers of `L` form a graded monoid under multiplication of sections. -/
noncomputable instance instGMonoid (L : C) : GradedMonoid.GMonoid (powSections L) where
  one_mul a := by
    obtain ⟨m, t⟩ := a
    change (⟨0 + m, mul (𝟙 (𝟙_ C) : powSections L 0) t⟩ : GradedMonoid (powSections L)) = ⟨m, t⟩
    refine (mk_eq (Nat.zero_add m) _).trans ?_
    congr 1
    rw [mul_def, mulMap_id]
    simp
  mul_one a := by
    obtain ⟨n, s⟩ := a
    change (⟨n + 0, mul s (𝟙 (𝟙_ C) : powSections L 0)⟩ : GradedMonoid (powSections L)) = ⟨n, s⟩
    rw [mul_def, mulMap_zero]
    exact congrArg (GradedMonoid.mk (A := powSections L) n) (Category.id_comp s)
  mul_assoc a b c := by
    obtain ⟨n, s⟩ := a; obtain ⟨m, t⟩ := b; obtain ⟨k, u⟩ := c
    change (⟨n + m + k, mul (mul s t) u⟩ : GradedMonoid (powSections L)) =
      ⟨n + (m + k), mul s (mul t u)⟩
    refine (mk_eq (Nat.add_assoc n m k) _).trans ?_
    congr 1
    rw [mul_def s (mul t u), mul_def (mul s t) u, mulMap_mul s t k, mul_def t u]
    simp

end Defs

section Preadditive

attribute [local implicit_reducible] tensorPow

variable [Preadditive C] {L : C} [(tensorRight L).Additive]

/-- Multiplication by the zero section is zero. -/
theorem mulMap_zero_section {n : ℕ} (m : ℕ) : mulMap (0 : powSections L n) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [mulMap_succ, ih]; exact (tensorRight L).map_zero _ _

/-- Multiplication by a section is additive in that section. -/
theorem mulMap_add {n : ℕ} (s t : powSections L n) (m : ℕ) :
    mulMap (s + t) m = mulMap s m + mulMap t m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [mulMap_succ, ih, mulMap_succ s m, mulMap_succ t m]
    exact (tensorRight L).map_add

/-- The section ring of `L` is a graded ring. -/
noncomputable instance instGRing : DirectSum.GRing (powSections L) where
  mul_zero _ := Limits.zero_comp
  zero_mul _ := by
    change mul 0 _ = 0
    rw [mul_def, mulMap_zero_section, Limits.comp_zero]
  mul_add s t u := by
    change mul s (t + u) = mul s t + mul s u
    rw [mul_def, mul_def, mul_def, Preadditive.add_comp]
  add_mul s t u := by
    change mul (s + t) u = mul s u + mul t u
    rw [mul_def, mul_def, mul_def, mulMap_add, Preadditive.comp_add]
  natCast n := n • 𝟙 (𝟙_ C)
  natCast_zero := by simp
  natCast_succ n := by rw [succ_nsmul]; rfl
  intCast n := n • 𝟙 (𝟙_ C)
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by
    change (Int.negSucc n) • 𝟙 (𝟙_ C) = _
    rw [Int.negSucc_eq, neg_smul]
    norm_cast

/-- The section ring `⨁_{n ≥ 0} (𝟙_ C ⟶ L ^⊗ n)`. -/
abbrev sectionRing (L : C) : Type v := ⨁ n : ℕ, powSections L n

/-- The section ring is a ring. -/
noncomputable instance instRing : Ring (sectionRing L) := inferInstance

end Preadditive

end DCAG.GradedSections
