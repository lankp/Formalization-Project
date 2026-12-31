/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FinitePresentation/ModuleDescent/ModuleColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tensor products and directed colimits of rings

Let `R = colim_i R_i` be a directed colimit of `A`-algebras.

## Main definitions

* `IsModuleColimit`: `R ⊗_A P` is the colimit of the modules `R_i ⊗_A P`.

## Main results

* `exists_baseChange_eq`: if `M` is finite and `u, u' : M → N` agree over `R`, they agree over some
  `R_i`.
-/

@[expose] public section

universe u v

open scoped TensorProduct

/-- For an algebra map `f : C → D`, the map `C ⊗ P → D ⊗ P` is semilinear over `f`. -/
theorem LinearMap.rTensor_toLinearMap_smul {A C D P : Type*} [CommRing A] [CommRing C]
    [CommRing D] [Algebra A C] [Algebra A D] [AddCommGroup P] [Module A P] (f : C →ₐ[A] D) (c : C)
    (x : C ⊗[A] P) :
    f.toLinearMap.rTensor P (c • x) = f c • f.toLinearMap.rTensor P x := by
  induction x using TensorProduct.inductionOn with
  | tmul b p => exact congrArg (· ⊗ₜ p) (map_mul f c b)
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

namespace DCAG.FinitePresentation.ColimitDescent

section Setup

variable {A : Type*} [CommRing A]
variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
variable {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
variable {S : Type*} [CommRing S] [Algebra A S]

/-- The transition `A`-algebra maps `φ_{ij} : R_i → R_j` of the directed
system, together with the functoriality laws `φ_{ii} = id` and
`φ_{jk} ∘ φ_{ij} = φ_{ik}`. -/
structure TransitionSystem
    (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j) : Prop where
  refl : ∀ (i : ι) (x : R i), φ (le_refl i) x = x
  trans : ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : R i),
    φ hjk (φ hij x) = φ (le_trans hij hjk) x

/-- Compatibility of the canonical maps `φ_i : R_i → R` with the transition
maps: `φ_j ∘ φ_{ij} = φ_i` for `i ≤ j`. -/
def IsCoconeAlg (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j)
    (ψ : ∀ i, R i →ₐ[A] S) : Prop :=
  ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : R i), ψ j (φ hij x) = ψ i x

/-- The canonical `A`-linear map `R_i ⊗_A P → S ⊗_A P` induced by the algebra
map `ψ i : R_i → S` (i.e. `(ψ i) ⊗ id_P`). -/
noncomputable def canonMod (ψ : ∀ i, R i →ₐ[A] S)
    (P : Type*) [AddCommGroup P] [Module A P] (i : ι) :
    (R i) ⊗[A] P →ₗ[A] S ⊗[A] P :=
  TensorProduct.map (ψ i).toLinearMap LinearMap.id

/-- The transition `A`-linear map `R_i ⊗_A P → R_j ⊗_A P` induced by
`φ_{ij} : R_i → R_j` (i.e. `φ_{ij} ⊗ id_P`). -/
noncomputable def transMod (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j)
    (P : Type*) [AddCommGroup P] [Module A P] ⦃i j : ι⦄ (hij : i ≤ j) :
    (R i) ⊗[A] P →ₗ[A] (R j) ⊗[A] P :=
  TensorProduct.map (φ hij).toLinearMap LinearMap.id

section MovedHelpers

variable {P : Type*} [AddCommGroup P] [Module A P]
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

omit [Preorder ι] in
omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
/-- `canonMod ψ P i` sends `r ⊗ p` to `ψ i r ⊗ p`. -/
@[simp] lemma canonMod_tmul (ψ : ∀ i, R i →ₐ[A] S) (i : ι) (r : R i) (p : P) :
    canonMod ψ P i (r ⊗ₜ[A] p) = (ψ i r) ⊗ₜ[A] p := rfl

omit [Preorder ι] in
omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
/-- `canonMod` is semilinear over `R_i → S`. -/
lemma canonMod_smul (ψ : ∀ i, R i →ₐ[A] S) (i : ι) (r : R i) (x : R i ⊗[A] P) :
    canonMod ψ P i (r • x) = ψ i r • canonMod ψ P i x :=
  LinearMap.rTensor_toLinearMap_smul (ψ i) r x

omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
/-- `transMod φ P hij` sends `r ⊗ p` to `φ hij r ⊗ p`. -/
@[simp] lemma transMod_tmul (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j)
    ⦃i j : ι⦄ (hij : i ≤ j) (r : R i) (p : P) :
    transMod φ P hij (r ⊗ₜ[A] p) = (φ hij r) ⊗ₜ[A] p := rfl

omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
/-- The transition map fixes elements `1 ⊗ p`. -/
lemma transMod_one_tmul (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j)
    ⦃i j : ι⦄ (hij : i ≤ j) (p : P) :
    transMod φ P hij ((1 : R i) ⊗ₜ[A] p) = (1 : R j) ⊗ₜ[A] p := by
  simp [transMod_tmul]

omit [AddCommGroup P] [Module A P] in
/-- A base change `1 ⊗ p`-equality, transported from `i` to a common `j` over a
finite set, via induction. -/
lemma exists_forall_one_tmul_eq
    (Q : ι → P → Prop)
    (hmono : ∀ ⦃i j : ι⦄, i ≤ j → ∀ p, Q i p → Q j p)
    (s : Finset P) (hs : ∀ p ∈ s, ∃ i, Q i p) :
    ∃ j, ∀ p ∈ s, Q j p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | @insert a t ha ih =>
      obtain ⟨ja, hja⟩ := hs a (Finset.mem_insert_self a t)
      obtain ⟨jt, hjt⟩ := ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
      obtain ⟨k, hak, htk⟩ := directed_of (· ≤ ·) ja jt
      refine ⟨k, fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hmono hak _ hja
      · exact hmono htk _ (hjt p hp)

omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
/-- Monotonicity: `1 ⊗ p = 1 ⊗ q` at level `i` propagates to any `j ≥ i`. -/
lemma one_tmul_eq_of_le
    (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j) {i j : ι} (hij : i ≤ j) {p q : P}
    (h : (1 : R i) ⊗ₜ[A] p = (1 : R i) ⊗ₜ[A] q) :
    (1 : R j) ⊗ₜ[A] p = (1 : R j) ⊗ₜ[A] q := by
  have := congrArg (transMod φ P hij) h
  rwa [transMod_one_tmul, transMod_one_tmul] at this

omit [Preorder ι] in
omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
/-- Naturality of `canonMod` with respect to a base-changed map. -/
lemma canonMod_baseChange (ψ : ∀ i, R i →ₐ[A] S) (u : M →ₗ[A] N) (i : ι)
    (y : (R i) ⊗[A] M) :
    canonMod ψ N i ((LinearMap.baseChange (R i) u) y)
      = (LinearMap.baseChange S u) (canonMod ψ M i y) := by
  induction y using TensorProduct.inductionOn with
  | tmul r m => simp [canonMod_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
/-- Naturality of `transMod` with respect to a base-changed map. -/
lemma transMod_baseChange (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j)
    (u : M →ₗ[A] N) ⦃i j : ι⦄ (hij : i ≤ j) (y : (R i) ⊗[A] M) :
    transMod φ N hij ((LinearMap.baseChange (R i) u) y)
      = (LinearMap.baseChange (R j) u) (transMod φ M hij y) := by
  induction y using TensorProduct.inductionOn with
  | tmul r m => simp [transMod_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

end MovedHelpers

/-- `S ⊗_A P` is the colimit of the modules `R_i ⊗_A P`: every element comes from some `R_i ⊗_A P`,
and two elements of `R_i ⊗_A P` have the same image if and only if they agree in `R_j ⊗_A P` for
some `j ≥ i`. -/
structure IsModuleColimit (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j)
    (ψ : ∀ i, R i →ₐ[A] S)
    (P : Type*) [AddCommGroup P] [Module A P] : Prop where
  /-- Joint surjectivity: every element of `S ⊗_A P` comes from some `R_i ⊗_A P`. -/
  jointly_surjective : ∀ x : S ⊗[A] P, ∃ (i : ι) (y : (R i) ⊗[A] P),
    canonMod ψ P i y = x
  /-- Equalizer condition: elements of `R_i ⊗_A P` mapping to the same element of
  `S ⊗_A P` already agree in `R_j ⊗_A P` for some `j ≥ i`. -/
  exists_eq_of_canonMod_eq : ∀ (i : ι) (y z : (R i) ⊗[A] P),
    canonMod ψ P i y = canonMod ψ P i z →
    ∃ (j : ι) (hij : i ≤ j), transMod φ P hij y = transMod φ P hij z

end Setup

section Statements

variable {A : Type*} [CommRing A]
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
variable {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
variable {S : Type*} [CommRing S] [Algebra A S]
variable (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j)
variable (ψ : ∀ i, R i →ₐ[A] S)

/-- If `M` is a finite `A`-module and `u, u' : M → N` are `A`-module maps whose base changes to `R`
agree, then their base changes to some `R_i` already agree. -/
@[stacks 05LI "(1)"]
theorem exists_baseChange_eq
    (hcolimN : IsModuleColimit φ ψ N)
    (hM : Module.Finite A M)
    (u u' : M →ₗ[A] N)
    (h : LinearMap.baseChange S u = LinearMap.baseChange S u') :
    ∃ i : ι, LinearMap.baseChange (R i) u = LinearMap.baseChange (R i) u' := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨s, hs⟩ := hM.fg_top
  obtain ⟨j, hj⟩ := exists_forall_one_tmul_eq (fun i m ↦ (1 : R i) ⊗ₜ[A] u m = 1 ⊗ₜ u' m)
    (fun _ _ hij _ ↦ one_tmul_eq_of_le φ hij) s fun m _ ↦ by
      have hm : (1 : S) ⊗ₜ[A] u m = 1 ⊗ₜ u' m := by simpa using LinearMap.congr_fun h (1 ⊗ₜ m)
      obtain ⟨j, hij, hj⟩ := hcolimN.exists_eq_of_canonMod_eq i₀ (1 ⊗ₜ u m) (1 ⊗ₜ u' m)
        (by simpa only [canonMod_tmul, map_one] using hm)
      exact ⟨j, by simpa only [transMod_one_tmul] using hj⟩
  have hu : TensorProduct.mk A (R j) N 1 ∘ₗ u = TensorProduct.mk A (R j) N 1 ∘ₗ u' :=
    LinearMap.ext_on hs hj
  refine ⟨j, LinearMap.restrictScalars_injective A (TensorProduct.ext' fun r m ↦ ?_)⟩
  simpa [TensorProduct.smul_tmul'] using congrArg (r • ·) (LinearMap.congr_fun hu m)

end Statements

end DCAG.FinitePresentation.ColimitDescent
