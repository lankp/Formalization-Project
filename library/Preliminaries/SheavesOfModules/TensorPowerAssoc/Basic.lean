/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorPowerAssoc/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.GradedSections.Braided
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The associativity constraint on the addition isomorphisms of tensor powers

## Main definitions

* `DCAG.GradedSections.powCongrIso`: the transport of a tensor power along an equality of exponents,
  as an isomorphism.
* `DCAG.GradedSections.powAddIso`: the multiplication isomorphism on the nonnegative tensor powers
  of `L`, `L ^⊗ n ⊗ L ^⊗ m ≅ L ^⊗ (n + m)`, defined by the same recursion as `powAdd`, whose
  underlying morphism is `powAdd L n m` (`powAddIso_hom`).

## Main results

* `DCAG.GradedSections.coherence_powAdd_assoc_zero`: the base case of `powAdd_assoc`, in free
  objects and an arbitrary morphism: the right unitor of a tensor product, read through naturality.
* `DCAG.GradedSections.coherence_powAdd_assoc_step`: the inductive step of `powAdd_assoc`, in free
  objects and arbitrary morphisms.
* `DCAG.GradedSections.powAdd_assoc_step`: the inductive step of `powAdd_assoc`, taking its
  inductive hypothesis as an argument.
* `DCAG.GradedSections.powAdd_assoc`: the addition morphisms of tensor powers are associative.
* `DCAG.GradedSections.powAdd_one_right`: the normalisation of the addition morphism in degree one.
* `DCAG.GradedSections.isIso_powAdd`: `powAdd` is an isomorphism, for every pair of nonnegative
  exponents.
* `DCAG.GradedSections.powAddIso_zero_right`: the right unit constraint: multiplication by the
  zeroth power on the right is the right unitor.
* `DCAG.GradedSections.powAddIso_zero_left`: the left unit constraint: multiplication by the zeroth
  power on the left is the left unitor, after the transport `0 + m = m`.
* `DCAG.GradedSections.powAddIso_one_right`: the normalisation in degree one, in isomorphism form:
  multiplication by the first tensor power is the left unitor of the second factor, whiskered into
  `L ^⊗ n`.
* `DCAG.GradedSections.powAddIso_assoc`: the associativity constraint, in isomorphism form.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory DCAG.TensorPowers
open CategoryTheory.MonoidalCategory (tensorPow)

namespace DCAG.GradedSections

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Coherence

/-- The base case of `powAdd_assoc`, in free objects and an arbitrary morphism: the right unitor of
a tensor product, read through naturality. -/
theorem coherence_powAdd_assoc_zero {A B P : C} (f : A ⊗ B ⟶ P) :
    (f ▷ 𝟙_ C) ≫ (ρ_ P).hom = (α_ A B (𝟙_ C)).hom ≫ (A ◁ (ρ_ B).hom) ≫ f := by
  monoidal

/-- The inductive step of `powAdd_assoc`, in free objects and arbitrary morphisms. -/
theorem coherence_powAdd_assoc_step {A B K M Q R : C} (g : B ⊗ K ⟶ Q) (r : A ⊗ Q ⟶ R) :
    (α_ (A ⊗ B) K M).inv ≫ ((α_ A B K).hom ≫ (A ◁ g) ≫ r) ▷ M =
      (α_ A B (K ⊗ M)).hom ≫ (A ◁ ((α_ B K M).inv ≫ (g ▷ M))) ≫ (α_ A Q M).inv ≫ (r ▷ M) := by
  monoidal

end Coherence

section Assoc

attribute [local implicit_reducible] tensorPow

/-- The inductive step of `powAdd_assoc`, taking its inductive hypothesis as an argument. -/
theorem powAdd_assoc_step {A B K M P Q R : C} (f : A ⊗ B ⟶ P) (g : B ⊗ K ⟶ Q) (h : P ⊗ K ⟶ R)
    (r : A ⊗ Q ⟶ R) (ih : (f ▷ K) ≫ h = (α_ A B K).hom ≫ (A ◁ g) ≫ r) :
    (f ▷ (K ⊗ M)) ≫ (α_ P K M).inv ≫ (h ▷ M) =
      (α_ A B (K ⊗ M)).hom ≫ (A ◁ ((α_ B K M).inv ≫ (g ▷ M))) ≫ (α_ A Q M).inv ≫ (r ▷ M) := by
  rw [← coherence_powAdd_assoc_step g r, ← ih, comp_whiskerRight, ← Category.assoc,
    associator_inv_naturality_left, Category.assoc]

/-- The addition morphisms of tensor powers are associative. -/
theorem powAdd_assoc (L : C) (n m : ℕ) : ∀ k : ℕ,
    (powAdd L n m ▷ tensorPow L k) ≫ powAdd L (n + m) k =
      (α_ (tensorPow L n) (tensorPow L m) (tensorPow L k)).hom ≫
        (tensorPow L n ◁ powAdd L m k) ≫ powAdd L n (m + k) ≫
          powCongr L (Nat.add_assoc n m k).symm
  | 0 => by
      change (powAdd L n m ▷ 𝟙_ C) ≫ (ρ_ (tensorPow L (n + m))).hom =
        (α_ (tensorPow L n) (tensorPow L m) (𝟙_ C)).hom ≫
          (tensorPow L n ◁ (ρ_ (tensorPow L m)).hom) ≫
            powAdd L n m ≫ 𝟙 (tensorPow L (n + m))
      rw [Category.comp_id]
      exact coherence_powAdd_assoc_zero (powAdd L n m)
  | k + 1 => by
      have he : powCongr L (Nat.add_assoc n m (k + 1)).symm =
          powCongr L (Nat.add_assoc n m k).symm ▷ L := (powCongr_whiskerRight L _ _).symm
      change (powAdd L n m ▷ (tensorPow L k ⊗ L)) ≫
          (α_ (tensorPow L (n + m)) (tensorPow L k) L).inv ≫ (powAdd L (n + m) k ▷ L) =
        (α_ (tensorPow L n) (tensorPow L m) (tensorPow L k ⊗ L)).hom ≫
          (tensorPow L n ◁ ((α_ (tensorPow L m) (tensorPow L k) L).inv ≫
            (powAdd L m k ▷ L))) ≫
              ((α_ (tensorPow L n) (tensorPow L (m + k)) L).inv ≫
                (powAdd L n (m + k) ▷ L)) ≫ powCongr L (Nat.add_assoc n m (k + 1)).symm
      rw [he]
      simp only [Category.assoc, ← comp_whiskerRight]
      exact powAdd_assoc_step (powAdd L n m) (powAdd L m k) (powAdd L (n + m) k)
        (powAdd L n (m + k) ≫ powCongr L (Nat.add_assoc n m k).symm) (powAdd_assoc L n m k)

/-- The normalisation of the addition morphism in degree one. -/
theorem powAdd_one_right (L : C) (n : ℕ) :
    powAdd L n 1 = tensorPow L n ◁ (λ_ L).hom := by
  rw [powAdd_succ, powAdd_zero]
  exact triangle_assoc_comp_right _ _

end Assoc

section Iso

attribute [local implicit_reducible] tensorPow

/-- The transport of a tensor power along an equality of exponents, as an isomorphism. -/
abbrev powCongrIso (L : C) {n m : ℕ} (h : n = m) : tensorPow L n ≅ tensorPow L m :=
  eqToIso (congrArg (tensorPow L) h)

/-- The multiplication isomorphism on the nonnegative tensor powers of `L`, `L ^⊗ n ⊗ L ^⊗ m ≅ L ^⊗
(n + m)`, defined by the same recursion as `powAdd`, whose underlying morphism is `powAdd L n m`
(`powAddIso_hom`). -/
@[sga "5 VI 1.3.4" "partial"]
def powAddIso (L : C) : (n m : ℕ) →
    (tensorPow L n ⊗ tensorPow L m ≅ tensorPow L (n + m))
  | _, 0 => ρ_ _
  | n, m + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (powAddIso L n m) L

/-- The multiplication isomorphism refines the addition morphism. -/
@[simp]
theorem powAddIso_hom (L : C) : ∀ (n m : ℕ), (powAddIso L n m).hom = powAdd L n m
  | _, 0 => rfl
  | n, m + 1 => by
      change (α_ (tensorPow L n) (tensorPow L m) L).inv ≫
        ((powAddIso L n m).hom ▷ L) = powAdd L n (m + 1)
      rw [powAddIso_hom L n m, powAdd_succ]

/-- `powAdd` is an isomorphism, for every pair of nonnegative exponents. -/
instance isIso_powAdd (L : C) (n m : ℕ) : IsIso (powAdd L n m) := by
  rw [← powAddIso_hom L n m]
  infer_instance

/-- The right unit constraint: multiplication by the zeroth power on the right is the right unitor.
-/
theorem powAddIso_zero_right (L : C) (n : ℕ) :
    powAddIso L n 0 = ρ_ (tensorPow L n) := rfl

/-- The left unit constraint: multiplication by the zeroth power on the left is the left unitor,
after the transport `0 + m = m`. -/
theorem powAddIso_zero_left (L : C) (m : ℕ) :
    powAddIso L 0 m ≪≫ powCongrIso L (Nat.zero_add m) = λ_ (tensorPow L m) :=
  Iso.ext (by simpa using powAdd_zero_left L m)

/-- The normalisation in degree one, in isomorphism form: multiplication by the first tensor power
is the left unitor of the second factor, whiskered into `L ^⊗ n`. -/
theorem powAddIso_one_right (L : C) (n : ℕ) :
    powAddIso L n 1 = whiskerLeftIso (tensorPow L n) (λ_ L) :=
  Iso.ext (by simpa using powAdd_one_right L n)

/-- The associativity constraint, in isomorphism form. -/
theorem powAddIso_assoc (L : C) (n m k : ℕ) :
    whiskerRightIso (powAddIso L n m) (tensorPow L k) ≪≫ powAddIso L (n + m) k =
      α_ (tensorPow L n) (tensorPow L m) (tensorPow L k) ≪≫
        whiskerLeftIso (tensorPow L n) (powAddIso L m k) ≪≫
          powAddIso L n (m + k) ≪≫ powCongrIso L (Nat.add_assoc n m k).symm :=
  Iso.ext (by simpa using powAdd_assoc L n m k)

end Iso

end DCAG.GradedSections

end
