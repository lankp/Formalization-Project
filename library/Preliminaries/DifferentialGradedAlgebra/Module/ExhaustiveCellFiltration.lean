/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/ExhaustiveCellFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; rewritten; the filtration and its
use in one file
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Preliminaries.DifferentialGradedAlgebra.Module.AdmissibleCriterion
public import Preliminaries.DifferentialGradedAlgebra.Module.GradedSubmodule
public import Preliminaries.DifferentialGradedAlgebra.Module.LeftOrthogonalAcyclic

/-!
# Differential graded modules with a triangular cell decomposition

Let `M` be a differential graded `A`-module whose graded module is a direct sum `⨁ₘ Lₘ`, `m ∈ ℕ`, of
differential graded modules without maps to acyclic modules in `K(A, d)`. If the differential of `M`
maps `Lₘ` into `L₀ ⊕ ⋯ ⊕ Lₘ`, with the differential of `Lₘ` as its component in `Lₘ`, then `M` has
no maps to acyclic modules in `K(A, d)` either: the elements whose coordinates of index at least `k`
vanish form a differential graded submodule `Fₖ`, with `Fₖ₊₁ / Fₖ = Lₖ`.

## Main definitions

* `DifferentialGradedModule.ExhaustiveCellData`: such a decomposition.
* `DifferentialGradedModule.ExhaustiveCellData.stage`: the submodule `Fₖ`.

## Main results

* `DifferentialGradedModule.leftOrthogonal_acyclic_of_exhaustiveCellData`.
* `DifferentialGradedModule.leftOrthogonal_acyclic_of_exhaustiveCellCoords`: the case that the `Lₘ`
  are direct sums of shifts of `A`.

## References

* [Stacks Project, Tag 09KM](https://stacks.math.columbia.edu/tag/09KM)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}

/-- A decomposition of the graded module of `M` into a direct sum of differential graded modules
that are orthogonal on the left to the acyclic modules, for which the differential of `M` maps the
`m`-th summand into the sum of the summands of index at most `m`, with the differential of the
`m`-th summand as its component there. -/
structure ExhaustiveCellData (M : DifferentialGradedModule.{u, u, u} A) where
  /-- The summands. -/
  layer : ℕ → DifferentialGradedModule.{u, u, u} A
  /-- The summands are orthogonal on the left to the acyclic modules. -/
  layer_leftOrthogonal : ∀ m : ℕ,
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj (layer m))
  /-- The coordinates of an element. -/
  coords : M.M ≃ₗ[R] (⨁ (m : ℕ), (layer m).M)
  /-- The coordinates respect the action of `A`. -/
  coords_smul : ∀ (a : A.A) (x : M.M) (m : ℕ),
    (coords (MulOpposite.op a • x)) m = MulOpposite.op a • (coords x) m
  /-- An element is homogeneous of degree `n` if and only if its coordinates are. -/
  mem_grading_iff : ∀ (n : ℤ) (x : M.M),
    x ∈ M.grading n ↔ ∀ m : ℕ, (coords x) m ∈ (layer m).grading n
  /-- If the coordinates of `x` of index at least `k` vanish, then so do those of `d x`. -/
  d_coords_eq_zero : ∀ (k : ℕ) (x : M.M), (∀ m : ℕ, k ≤ m → (coords x) m = 0) →
    ∀ m : ℕ, k ≤ m → (coords (M.d x)) m = 0
  /-- If the coordinates of `x` of index greater than `k` vanish, then the `k`-th coordinate of
  `d x` is the differential of the `k`-th coordinate of `x`. -/
  d_coords : ∀ (k : ℕ) (x : M.M), (∀ m : ℕ, k + 1 ≤ m → (coords x) m = 0) →
    (coords (M.d x)) k = (layer k).d ((coords x) k)

namespace ExhaustiveCellData

variable {M : DifferentialGradedModule.{u, u, u} A} (D : ExhaustiveCellData M)

/-- The `m`-th coordinate, as a linear map. -/
def coord (m : ℕ) : M.M →ₗ[R] (D.layer m).M :=
  (DirectSum.component R ℕ (fun m ↦ (D.layer m).M) m).comp (D.coords : M.M →ₗ[R] _)

/-- The `m`-th coordinate of `x` is the `m`-th component of `D.coords x`. -/
@[simp] theorem coord_apply (m : ℕ) (x : M.M) : D.coord m x = (D.coords x) m := rfl

/-- Elements with the same coordinates are equal. -/
theorem coord_ext {x y : M.M} (h : ∀ m : ℕ, D.coord m x = D.coord m y) : x = y :=
  D.coords.injective (DirectSum.ext h)

/-- The submodule `Fₖ` of the elements whose coordinates of index at least `k` vanish. -/
def stage (k : ℕ) : GradedSub M where
  carrier :=
    { carrier := {x : M.M | ∀ m : ℕ, k ≤ m → D.coord m x = 0}
      add_mem' := fun hx hy m hm ↦ by rw [map_add, hx m hm, hy m hm, add_zero]
      zero_mem' := fun m _ ↦ map_zero (D.coord m)
      smul_mem' := fun c x hx m hm ↦ by
        rw [coord_apply, ← MulOpposite.op_unop c, D.coords_smul, ← coord_apply, hx m hm,
          smul_zero] }
  decompose_mem n x hx m hm := by
    have h := DirectSum.coe_decompose_apply_map (R := R) M.grading (D.layer m).grading (D.coord m)
      (fun p y hy ↦ (D.mem_grading_iff p y).1 hy m) x n
    rw [hx m hm, DirectSum.decompose_zero] at h
    exact h.symm
  d_mem x hx := D.d_coords_eq_zero k x hx

/-- The submodules `Fₖ` increase with `k`. -/
theorem stage_le_succ (k : ℕ) : (D.stage k).carrier ≤ (D.stage (k + 1)).carrier :=
  fun _ hx m hm ↦ hx m (by lia)

/-- Every element lies in some `Fₖ`. -/
theorem exists_mem_stage (x : M.M) : ∃ k : ℕ, x ∈ (D.stage k).carrier := by
  classical
  obtain ⟨k, hk⟩ := (D.coords x).support.bddAbove
  refine ⟨k + 1, fun m hm ↦ by_contra fun h ↦ ?_⟩
  have := hk (DFinsupp.mem_support_iff.mpr h)
  lia

/-- The endomorphism of `M` that replaces the coordinates of index at least `k` by zero. -/
def trunc (k : ℕ) : M.M →ₗ[R] M.M :=
  D.coords.symm.toLinearMap ∘ₗ
    (DirectSum.lmap fun m ↦ if m < k then LinearMap.id else 0) ∘ₗ D.coords.toLinearMap

/-- The coordinates of the truncation of `x`. -/
theorem coord_trunc (k m : ℕ) (x : M.M) :
    D.coord m (D.trunc k x) = if m < k then D.coord m x else 0 := by
  have h : D.coord m (D.trunc k x) = (if m < k then LinearMap.id else 0 : _ →ₗ[R] _)
    (D.coord m x) :=
    congrArg (fun y : ⨁ m, (D.layer m).M ↦ y m) (D.coords.apply_symm_apply _)
  rw [h]
  split_ifs <;> rfl

/-- The inclusion `Fₖ ⟶ Fₖ₊₁` is an admissible monomorphism. -/
theorem isAdmissibleMono_incl_stage (k : ℕ) :
    IsAdmissibleMono (GradedSub.incl (D.stage_le_succ k)) := by
  refine GradedSub.isAdmissibleMono_incl _ (D.trunc k) (fun x a ↦ D.coord_ext fun m ↦ ?_)
    (fun n x hx ↦ (D.mem_grading_iff n _).2 fun m ↦ ?_) (fun x _ m hm ↦ ?_)
    fun x hx ↦ D.coord_ext fun m ↦ ?_
  · rw [coord_trunc, coord_apply, coord_apply, D.coords_smul, D.coords_smul, ← coord_apply D m
      (D.trunc k x),
      coord_trunc]
    split_ifs
    · rfl
    · rw [smul_zero]
  · rw [← coord_apply, coord_trunc]
    split_ifs
    · exact (D.mem_grading_iff n x).1 hx m
    · exact zero_mem _
  · rw [coord_trunc, ite_eq_right (by lia)]
  · rw [coord_trunc]
    split_ifs with h
    · rfl
    · exact (hx m (by lia)).symm

/-- The `k`-th coordinate, as a homomorphism `Fₖ₊₁ ⟶ Lₖ`. -/
def layerHom (k : ℕ) : (D.stage (k + 1)).obj ⟶ D.layer k where
  toFun := D.coord k ∘ₗ (D.stage (k + 1)).ι.toFun
  map_smul x a := D.coords_smul a ((D.stage (k + 1)).ι.toFun x) k
  map_grading n _ hx := (D.mem_grading_iff n _).1 hx k
  map_d := LinearMap.ext fun x ↦ D.d_coords k _ x.2

/-- The sequence `Fₖ ⟶ Fₖ₊₁ ⟶ Lₖ` is an admissible short exact sequence. -/
theorem isAdmissibleShortExact_layerHom (k : ℕ) :
    IsAdmissibleShortExact (GradedSub.incl (D.stage_le_succ k)) (D.layerHom k) := by
  classical
  refine isAdmissibleShortExact_of_ker_eq_range _ _ (D.isAdmissibleMono_incl_stage k) (fun y ↦ ?_)
    (le_antisymm (fun x hx ↦ ?_) ?_)
  · have h (m : ℕ) : D.coord m (D.coords.symm (DirectSum.of (fun m ↦ (D.layer m).M) k y)) =
        DirectSum.of (fun m ↦ (D.layer m).M) k y m :=
      congrArg (fun y : ⨁ m, (D.layer m).M ↦ y m) (D.coords.apply_symm_apply _)
    exact ⟨⟨_, fun m hm ↦ (h m).trans (DirectSum.of_eq_of_ne _ _ _ (by lia))⟩,
      (h k).trans (DirectSum.of_eq_same _ _)⟩
  · refine ⟨⟨(D.stage (k + 1)).ι.toFun x, fun m hm ↦ ?_⟩, rfl⟩
    rcases hm.eq_or_lt with rfl | h
    · exact hx
    · exact x.2 m h
  · rintro _ ⟨y, rfl⟩
    exact y.2 k le_rfl

end ExhaustiveCellData

/-- A differential graded module with a triangular cell decomposition is orthogonal on the left to
the acyclic modules. -/
theorem leftOrthogonal_acyclic_of_exhaustiveCellData {M : DifferentialGradedModule.{u, u, u} A}
    (D : ExhaustiveCellData M) : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj M) := by
  refine leftOrthogonal_acyclic_of_admissibleFiltration (ι := fun k ↦ (D.stage k).ι)
    (fun k ↦ (D.stage k).ι_injective) (fun _ _ ↦ rfl) D.isAdmissibleShortExact_layerHom
    (fun x ↦ (D.exists_mem_stage x).imp fun k hk ↦ ⟨⟨x, hk⟩, rfl⟩) ?_ D.layer_leftOrthogonal
  have h : 𝟙 (D.stage 0).obj = 0 := Hom.ext (LinearMap.ext fun x ↦ (D.stage 0).ι_injective
    (D.coord_ext fun m ↦ (x.2 m m.zero_le).trans (map_zero (D.coord m)).symm))
  intro Y f _
  rw [← Category.id_comp f, ← (toHomotopyCategory A).map_id, h, Functor.map_zero, Limits.zero_comp]

/-! ### Direct sums of shifts of the algebra -/

section CellCoords

variable {M : DifferentialGradedModule.{u, u, u} A} {I : ℕ → Type u} (sh : ∀ m, I m → ℤ)
  (coords : M.M ≃ₗ[R] ⨁ (m : ℕ), (⨁ (_ : I m), A.A))
  (coords_smul : ∀ (a : A.A) (x : M.M) (m : ℕ),
    (coords (MulOpposite.op a • x)) m = MulOpposite.op a • (coords x) m)
  (mem_grading_iff : ∀ (n : ℤ) (x : M.M),
    x ∈ M.grading n ↔ ∀ (m : ℕ) (i : I m), ((coords x) m) i ∈ A.grading (n + sh m i))
  (d_coords_eq_zero : ∀ (k : ℕ) (x : M.M), (∀ m : ℕ, k ≤ m → (coords x) m = 0) →
    ∀ m : ℕ, k ≤ m → (coords (M.d x)) m = 0)
  (d_coords : ∀ (k : ℕ) (x : M.M), (∀ m : ℕ, k + 1 ≤ m → (coords x) m = 0) →
    ∀ i : I k, ((coords (M.d x)) k) i = ((-1 : ℤ) ^ (sh k i).natAbs) • A.d (((coords x) k) i))

include coords_smul mem_grading_iff d_coords_eq_zero d_coords in
/-- A differential graded module with a triangular cell decomposition whose summands are direct sums
of shifts of `A` is orthogonal on the left to the acyclic modules. -/
theorem leftOrthogonal_acyclic_of_exhaustiveCellCoords :
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj M) :=
  leftOrthogonal_acyclic_of_exhaustiveCellData
    { layer := fun m ↦ directSumShifts A (sh m)
      layer_leftOrthogonal := fun m ↦ leftOrthogonal_acyclic_directSumShifts A (sh m)
      coords := coords
      coords_smul := coords_smul
      mem_grading_iff := mem_grading_iff
      d_coords_eq_zero := d_coords_eq_zero
      d_coords := fun k x hx ↦ DirectSum.ext fun i ↦ (d_coords k x hx i).trans (by
        rw [← Int.coe_negOnePow]
        rfl) }

end CellCoords

end DifferentialGradedModule
