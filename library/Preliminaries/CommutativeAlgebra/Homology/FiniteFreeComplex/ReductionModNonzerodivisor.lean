/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/FiniteFreeComplex/ReductionModNonzerodivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Reduction of an exact complex modulo a nonzerodivisor

## Main results

* `exactAtSucc_quotient_of_nonzerodivisor`: exactness of a complex of finite free modules in degrees
  `≥ 1` gives exactness in degrees `≥ 2` of its reduction modulo a nonzerodivisor.

## References

* [Stacks Project, Tag 00MZ](https://stacks.math.columbia.edu/tag/00MZ)
-/

@[expose] public section

open LinearMap Submodule Matrix

variable {R : Type*} [CommRing R]

/-- The complex condition `φ i * φ (i+1) = 0` for a family of matrices representing differentials
`φ i : R^{n (i+1)} → R^{n i}`. -/
def IsMatrixComplex (n : ℕ → ℕ)
    (φ : (i : ℕ) → Matrix (Fin (n i)) (Fin (n (i + 1))) R) : Prop :=
  ∀ i, (φ i) * (φ (i + 1)) = 0

/-- Exactness at the module `R^{n (i+1)}` in position `i+1`:
`ker (φ i).mulVecLin = range (φ (i+1)).mulVecLin`. -/
def ExactAtSucc (n : ℕ → ℕ)
    (φ : (i : ℕ) → Matrix (Fin (n i)) (Fin (n (i + 1))) R) (i : ℕ) : Prop :=
  LinearMap.ker (φ i).mulVecLin = LinearMap.range (φ (i + 1)).mulVecLin

/-- Reduction modulo `x`: each matrix reduced entrywise along the quotient map `R → R/xR`. -/
def reduceMat (x : R) (n : ℕ → ℕ)
    (φ : (i : ℕ) → Matrix (Fin (n i)) (Fin (n (i + 1))) R)
    (i : ℕ) : Matrix (Fin (n i)) (Fin (n (i + 1))) (R ⧸ Ideal.span {x}) :=
  (φ i).map (Ideal.Quotient.mk (Ideal.span {x}))

/-- Let `φ : R^{n (•+1)} → R^{n •}` be a complex of finite free modules, exact at the positions
`1, …, e`. If `x` is a nonzerodivisor of `R`, the complex `φ mod x` is exact at the positions
`2, …, e`. -/
@[stacks 00MZ]
theorem exactAtSucc_quotient_of_nonzerodivisor (R : Type*) [CommRing R]
    (e : ℕ) (n : ℕ → ℕ)
    (φ : (i : ℕ) → Matrix (Fin (n i)) (Fin (n (i + 1))) R)
    (hcomplex : IsMatrixComplex n φ)
    (x : R)
    (hxnzd : ∀ r : R, x * r = 0 → r = 0)
    (hexact : ∀ i, i < e → ExactAtSucc n φ i) :
    ∀ i, 1 ≤ i → i < e → ExactAtSucc n (reduceMat x n φ) i := by
  rintro (_ | i) hi hie
  · lia
  have hmap {p q : ℕ} (M : Matrix (Fin p) (Fin q) R) (v : Fin q → R) :
      M.map (Ideal.Quotient.mk (Ideal.span {x})) *ᵥ (Ideal.Quotient.mk (Ideal.span {x}) ∘ v) =
        Ideal.Quotient.mk (Ideal.span {x}) ∘ (M *ᵥ v) :=
    funext fun k ↦ ((Ideal.Quotient.mk (Ideal.span {x})).map_mulVec M v k).symm
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, reduceMat, hmap] at hv
    have hdvd k : ∃ c, (φ (i + 1) *ᵥ v) k = x * c :=
      Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hv k))
    choose w hw using hdvd
    replace hw : φ (i + 1) *ᵥ v = x • w := funext hw
    have hw₀ : w ∈ LinearMap.ker (φ i).mulVecLin := by
      refine LinearMap.mem_ker.2 (funext fun k ↦ hxnzd _ (congrFun (?_ : x • φ i *ᵥ w = 0) k))
      rw [← Matrix.mulVec_smul, ← hw, Matrix.mulVec_mulVec, hcomplex, Matrix.zero_mulVec]
    rw [hexact i (by lia)] at hw₀
    obtain ⟨u, rfl⟩ := hw₀
    have hvu : v - x • u ∈ LinearMap.ker (φ (i + 1)).mulVecLin := by
      rw [LinearMap.mem_ker, map_sub, map_smul, Matrix.mulVecLin_apply, hw, sub_self]
    rw [hexact (i + 1) hie] at hvu
    obtain ⟨t, ht⟩ := hvu
    refine ⟨Ideal.Quotient.mk _ ∘ t, ?_⟩
    rw [Matrix.mulVecLin_apply, reduceMat, hmap, ← Matrix.mulVecLin_apply, ht]
    ext k
    simp
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, reduceMat, reduceMat, ← Matrix.map_mul,
      hcomplex]
    simp
