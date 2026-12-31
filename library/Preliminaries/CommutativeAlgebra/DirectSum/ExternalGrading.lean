/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DirectSum/ExternalGrading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# An external direct sum of rings is a graded ring

## Main definitions

* `DCAG.ExternalGrading.summand`: the `i`-th summand of `⨁ i, A i`, as an `AddSubgroup`.
* `DCAG.ExternalGrading.summandEquiv`: its isomorphism with `A i`.
* `DCAG.ExternalGrading.gradedRing`: the grading of `⨁ i, A i` by its summands, for a
  `DirectSum.GRing A`.

## Main results

* `DCAG.ExternalGrading.mem_irrelevant_iff_degree_zero_eq_zero`: an element lies in the irrelevant
  ideal if and only if its component of degree zero vanishes.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV) — the graded ring whose
  carrier is an external direct sum, and the reason this bridge is needed.
-/

@[expose] public section

open DirectSum

universe u v

namespace DCAG.ExternalGrading

section Carrier

variable {ι : Type u} [DecidableEq ι] {A : ι → Type v} [∀ i, AddCommGroup (A i)]

/-- The `i`-th summand of a direct sum, as an additive subgroup. -/
def summand (A : ι → Type v) [∀ i, AddCommGroup (A i)] (i : ι) : AddSubgroup (⨁ i, A i) :=
  (DirectSum.of A i).range

/-- An element lies in the `i`-th summand if and only if it is `DirectSum.of A i a` for some
`a : A i`. -/
theorem mem_summand_iff {i : ι} {x : ⨁ i, A i} :
    x ∈ summand A i ↔ ∃ a : A i, DirectSum.of A i a = x := Iff.rfl

/-- The element `DirectSum.of A i a` lies in the `i`-th summand. -/
theorem of_mem_summand (i : ι) (a : A i) : DirectSum.of A i a ∈ summand A i := ⟨a, rfl⟩

/-- The isomorphism of `A i` with the `i`-th summand. -/
def summandEquiv (A : ι → Type v) [∀ i, AddCommGroup (A i)] (i : ι) : A i ≃+ summand A i where
  toFun a := ⟨DirectSum.of A i a, of_mem_summand i a⟩
  invFun x := (x : ⨁ i, A i) i
  left_inv a := DirectSum.of_eq_same i a
  right_inv := by
    rintro ⟨x, a, rfl⟩
    exact Subtype.ext (congrArg (DirectSum.of A i) (DirectSum.of_eq_same i a))
  map_add' a b := Subtype.ext (map_add (DirectSum.of A i) a b)

/-- The image of `a : A i` under `DCAG.ExternalGrading.summandEquiv` is `DirectSum.of A i a`. -/
@[simp] theorem summandEquiv_apply_coe (i : ι) (a : A i) :
    ((summandEquiv A i a : summand A i) : ⨁ i, A i) = DirectSum.of A i a := rfl

/-- The decomposition of a direct sum into its summands. -/
noncomputable def decomposeHom (A : ι → Type v) [∀ i, AddCommGroup (A i)] :
    (⨁ i, A i) →+ ⨁ i, summand A i :=
  DirectSum.map fun i ↦ (summandEquiv A i).toAddMonoidHom

/-- The decomposition of `DirectSum.of A i a`. -/
@[simp] theorem decomposeHom_of (i : ι) (a : A i) :
    decomposeHom A (DirectSum.of A i a) =
      DirectSum.of (fun i ↦ summand A i) i (summandEquiv A i a) :=
  DirectSum.map_of _ i a

end Carrier

section Ring

variable {ι : Type u} [DecidableEq ι] [AddMonoid ι] {A : ι → Type v}
  [∀ i, AddCommGroup (A i)] [DirectSum.GRing A]

/-- The summands form a graded monoid. -/
instance gradedMonoid : SetLike.GradedMonoid (summand A) where
  one_mem := ⟨GradedMonoid.GOne.one, DirectSum.of_zero_one A⟩
  mul_mem := by
    rintro i j x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨GradedMonoid.GMul.mul a b, (DirectSum.of_mul_of a b).symm⟩

/-- The summands decompose the direct sum. -/
noncomputable instance decomposition : DirectSum.Decomposition (summand A) where
  decompose' := decomposeHom A
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i a => rw [decomposeHom_of, DirectSum.coeAddMonoidHom_of, summandEquiv_apply_coe]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i a =>
        obtain ⟨b, hb⟩ := a.2
        rw [DirectSum.coeAddMonoidHom_of, ← hb, decomposeHom_of]
        exact congrArg _ (Subtype.ext hb)
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- A direct sum with a graded ring structure is a graded ring in the internal sense. -/
noncomputable instance gradedRing : GradedRing (summand A) where

/-- The canonical decomposition of `DirectSum.of A i a`. -/
theorem decompose_of (i : ι) (a : A i) :
    DirectSum.decompose (summand A) (DirectSum.of A i a) =
      DirectSum.of (fun i ↦ summand A i) i (summandEquiv A i a) :=
  decomposeHom_of i a

/-- The `i`-th component of the canonical decomposition of `x` is `DirectSum.of A i (x i)`. -/
theorem coe_decompose_apply (x : ⨁ i, A i) (i : ι) :
    ((DirectSum.decompose (summand A) x i : summand A i) : ⨁ i, A i) =
      DirectSum.of A i (x i) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j a =>
      rw [decompose_of]
      by_cases h : i = j
      · subst h
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same, summandEquiv_apply_coe]
      · have h1 := DirectSum.of_eq_of_ne (β := fun k ↦ (summand A k : Type _)) j i
          (summandEquiv A j a) h
        have h2 := DirectSum.of_eq_of_ne j i a h
        rw [h1, h2]
        simp
  | add x y hx hy =>
      rw [DirectSum.decompose_add, DFinsupp.add_apply, AddSubgroup.coe_add, hx, hy,
        DFinsupp.add_apply, map_add]

/-- The component of degree zero of `x` is `DirectSum.of A 0 (x 0)`. -/
theorem proj_zero_apply (x : ⨁ i, A i) :
    GradedRing.proj (summand A) 0 x = DirectSum.of A 0 (x 0) :=
  coe_decompose_apply x 0

end Ring

section Irrelevant

variable {ι : Type u} [DecidableEq ι] [AddCommMonoid ι] [PartialOrder ι]
  [CanonicallyOrderedAdd ι] {A : ι → Type v} [∀ i, AddCommGroup (A i)] [DirectSum.GRing A]

/-- An element lies in the irrelevant ideal if and only if its component of degree zero vanishes. -/
theorem mem_irrelevant_iff_degree_zero_eq_zero (x : ⨁ i, A i) :
    x ∈ HomogeneousIdeal.irrelevant (summand A) ↔ x 0 = 0 := by
  rw [HomogeneousIdeal.mem_irrelevant_iff, proj_zero_apply]
  exact ⟨fun h ↦ by simpa using congrArg (fun z : ⨁ i, A i ↦ z 0) h, fun h ↦ by rw [h]; simp⟩

/-- The summands of nonzero degree lie in the irrelevant ideal. -/
theorem of_mem_irrelevant {i : ι} (hi : i ≠ 0) (a : A i) :
    DirectSum.of A i a ∈ HomogeneousIdeal.irrelevant (summand A) := by
  classical
  rw [mem_irrelevant_iff_degree_zero_eq_zero, DirectSum.of_eq_of_ne i 0 a (Ne.symm hi)]

end Irrelevant

end DCAG.ExternalGrading
