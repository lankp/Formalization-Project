/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StrictCommDGAlgebra
public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The colimit of a sequence of differential graded algebras

The colimit of a sequence $B_0 \to B_1 \to \cdots$ of strictly graded-commutative differential
graded algebras is a strictly graded-commutative differential graded algebra.  Its elements of
degree `m` come from elements of degree `m` of some $B_n$, and a relation between the images of
elements of $B_n$ holds already in some $B_k$ with $k\ge n$.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.colimit`: the colimit.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.colimitInclusion`: the maps from the stages.

## Main results

* `DividedPowers.TateResolution.StrictCommDGAlgebra.exists_colimitInclusion_eq₂`: two homogeneous
  elements of the colimit come from homogeneous elements of one stage.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.exists_chainMap_eq`: two elements of stages
  which agree in the colimit agree in a later stage.

## Implementation notes

AxiomMath's `chainColimit` is the colimit of a sequence of algebras with divided powers. Here the
algebras have none.

## Tags

differential graded algebra, direct limit
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

open scoped DirectSum

namespace StrictCommDGAlgebra

variable {R : Type u} [CommRing R] (B : ℕ → StrictCommDGAlgebra.{u, v} R)
  (f : ∀ n, (B n).carrier →ₐ[R] (B (n + 1)).carrier)

/-- The composite $B_m \to B_k$ of the maps of the sequence, for $m\le k$. -/
noncomputable def chainMap (m k : ℕ) (h : m ≤ k) : (B m).carrier →ₐ[R] (B k).carrier :=
  Nat.leRec (motive := fun k _ ↦ (B m).carrier →ₐ[R] (B k).carrier) (AlgHom.id R _)
    (fun k _ g ↦ (f k).comp g) h

/-- The map $B_m \to B_m$ of the sequence is the identity. -/
theorem chainMap_self (m : ℕ) : chainMap B f m m le_rfl = AlgHom.id R _ :=
  Nat.leRec_self _ _

/-- For $m \le k$, the map $B_m \to B_{k+1}$ is the map $B_m \to B_k$ followed by the map
$B_k \to B_{k+1}$ of the sequence. -/
theorem chainMap_succ {m k : ℕ} (h : m ≤ k) :
    chainMap B f m (k + 1) (h.trans k.le_succ) = (f k).comp (chainMap B f m k h) :=
  Nat.leRec_succ _ _ h

instance chainMap_directedSystem :
    DirectedSystem (fun n ↦ (B n).carrier) (fun m k h ↦ chainMap B f m k h) where
  map_self m x := by rw [chainMap_self, AlgHom.id_apply]
  map_map k j i hij hjk x := by
    induction hjk with
    | refl => rw [chainMap_self, AlgHom.id_apply]
    | step h ih =>
      rw [chainMap_succ B f h, chainMap_succ B f (hij.trans h), AlgHom.comp_apply, ih,
        AlgHom.comp_apply]

variable {B f}

/-- If the maps $B_n \to B_{n+1}$ preserve the degrees, then so do the composites $B_n \to B_k$ for
$n \le k$. -/
theorem chainMap_mem_grade (hf : ∀ n m, ∀ x ∈ (B n).grade m, f n x ∈ (B (n + 1)).grade m)
    {n k : ℕ} (h : n ≤ k) {m : ℕ} {x : (B n).carrier} (hx : x ∈ (B n).grade m) :
    chainMap B f n k h x ∈ (B k).grade m := by
  induction h with
  | refl => rwa [chainMap_self]
  | step h ih => rw [chainMap_succ B f h]; exact hf _ _ _ ih

/-- If the maps $B_n \to B_{n+1}$ commute with the differentials, then so do the composites
$B_n \to B_k$ for $n \le k$. -/
theorem differential_chainMap
    (hd : ∀ n x, (B (n + 1)).differential (f n x) = f n ((B n).differential x))
    {n k : ℕ} (h : n ≤ k) (x : (B n).carrier) :
    (B k).differential (chainMap B f n k h x) = chainMap B f n k h ((B n).differential x) := by
  induction h with
  | refl => rw [chainMap_self, AlgHom.id_apply, AlgHom.id_apply]
  | step h ih =>
    rw [chainMap_succ B f h, AlgHom.comp_apply, hd, ih, AlgHom.comp_apply]

variable (B f)

/-- The carrier of the colimit.  An abbreviation, so that the graded ring structure of a direct
limit applies. -/
abbrev ColimitCarrier : Type v :=
  DirectLimit (fun n ↦ (B n).carrier) (fun m k h ↦ chainMap B f m k h)

/-- The map from a stage to the colimit. -/
noncomputable def colimitInclusion (n : ℕ) : (B n).carrier →ₐ[R] ColimitCarrier B f :=
  DirectLimit.Algebra.of _ (fun m k h ↦ chainMap B f m k h) n

/-- For $n \le k$, an element of $B_n$ and its image in $B_k$ have the same image in the colimit. -/
theorem colimitInclusion_chainMap {n k : ℕ} (h : n ≤ k) (x : (B n).carrier) :
    colimitInclusion B f k (chainMap B f n k h x) = colimitInclusion B f n x :=
  DirectLimit.Algebra.of_f (f := fun m k h ↦ chainMap B f m k h) h x

/-- An element of $B_n$ and its image in $B_{n+1}$ have the same image in the colimit. -/
theorem colimitInclusion_step (n : ℕ) (x : (B n).carrier) :
    colimitInclusion B f (n + 1) (f n x) = colimitInclusion B f n x := by
  rw [← colimitInclusion_chainMap B f n.le_succ x, chainMap_succ B f le_rfl, chainMap_self,
    AlgHom.comp_apply, AlgHom.id_apply]

/-- Every element of the colimit is the image of an element of some stage $B_n$. -/
theorem exists_colimitInclusion (x : ColimitCarrier B f) :
    ∃ n y, colimitInclusion B f n y = x := by
  obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨n, y, rfl⟩

/-- Two elements of stages which agree in the colimit agree in a later stage. -/
theorem exists_chainMap_eq {n n' : ℕ} {x : (B n).carrier} {x' : (B n').carrier}
    (hx : colimitInclusion B f n x = colimitInclusion B f n' x') :
    ∃ k, ∃ h : n ≤ k, ∃ h' : n' ≤ k, chainMap B f n k h x = chainMap B f n' k h' x' :=
  Quotient.exact hx

/-- The elements of degree `m` of the colimit: the images of the elements of degree `m`. -/
noncomputable def colimitGrade (hf : ∀ n m, ∀ x ∈ (B n).grade m, f n x ∈ (B (n + 1)).grade m)
    (m : ℕ) : Submodule R (ColimitCarrier B f) where
  carrier := {x | ∃ n, ∃ y ∈ (B n).grade m, colimitInclusion B f n y = x}
  zero_mem' := ⟨0, 0, zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨n, y, hy, rfl⟩ ⟨k, z, hz, rfl⟩
    refine ⟨max n k, _, add_mem (chainMap_mem_grade hf (le_max_left n k) hy)
      (chainMap_mem_grade hf (le_max_right n k) hz), ?_⟩
    rw [map_add, colimitInclusion_chainMap, colimitInclusion_chainMap]
  smul_mem' := by
    rintro r _ ⟨n, y, hy, rfl⟩
    exact ⟨n, r • y, Submodule.smul_mem _ r hy, map_smul _ r y⟩

section Grading

variable {B f} (hf : ∀ n m, ∀ x ∈ (B n).grade m, f n x ∈ (B (n + 1)).grade m)

/-- The maps from the stages to the colimit preserve the degrees. -/
theorem colimitInclusion_mem_grade {n m : ℕ} {x : (B n).carrier} (hx : x ∈ (B n).grade m) :
    colimitInclusion B f n x ∈ colimitGrade B f hf m :=
  ⟨n, x, hx, rfl⟩

/-- The homogeneous components of the image in the colimit of an element of a stage. -/
noncomputable def stageDecompose (n : ℕ) :
    (B n).carrier →ₗ[R] ⨁ m, colimitGrade B f hf m :=
  DirectSum.lmap (fun _ ↦ (colimitInclusion B f n).toLinearMap.restrict
      fun _ hx ↦ colimitInclusion_mem_grade hf hx) ∘ₗ
    (DirectSum.decomposeLinearEquiv (B n).grade).toLinearMap

/-- For an element `x` of degree `m` of a stage, the family of the homogeneous components of its
image in the colimit is that image, placed in degree `m`. -/
theorem stageDecompose_of_mem {n m : ℕ} {x : (B n).carrier} (hx : x ∈ (B n).grade m) :
    stageDecompose hf n x =
      DirectSum.of (fun m ↦ colimitGrade B f hf m) m ⟨_, colimitInclusion_mem_grade hf hx⟩ := by
  rw [stageDecompose, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx]
  exact DirectSum.lmap_lof ..

/-- For $n \le k$, an element of $B_n$ and its image in $B_k$ have the same homogeneous components
in the colimit. -/
theorem stageDecompose_chainMap {n k : ℕ} (h : n ≤ k) (x : (B n).carrier) :
    stageDecompose hf k (chainMap B f n k h x) = stageDecompose hf n x := by
  induction x using DirectSum.Decomposition.inductionOn (B n).grade with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous m x =>
    rw [stageDecompose_of_mem hf (chainMap_mem_grade hf h x.2), stageDecompose_of_mem hf x.2]
    congr 1
    exact Subtype.ext (colimitInclusion_chainMap B f h _)

/-- The homogeneous components of an element of the colimit. -/
noncomputable def colimitDecompose :
    ColimitCarrier B f →ₗ[R] ⨁ m, colimitGrade B f hf m :=
  DirectLimit.Module.lift R ℕ _ (fun m k h ↦ chainMap B f m k h) (stageDecompose hf)
    fun _ _ h x ↦ stageDecompose_chainMap hf h x

/-- The homogeneous components of the image in the colimit of an element `x` of a stage are those
given by `stageDecompose` at `x`. -/
theorem colimitDecompose_inclusion (n : ℕ) (x : (B n).carrier) :
    colimitDecompose hf (colimitInclusion B f n x) = stageDecompose hf n x :=
  rfl

/-- The colimit is a graded algebra. -/
@[instance_reducible]
noncomputable def colimitGradedAlgebra : GradedAlgebra (colimitGrade B f hf) where
  __ : DirectSum.Decomposition (colimitGrade B f hf) :=
    DirectSum.Decomposition.ofLinearMap _ (colimitDecompose hf)
      (LinearMap.ext fun x ↦ by
        obtain ⟨n, x, rfl⟩ := exists_colimitInclusion B f x
        rw [LinearMap.comp_apply, colimitDecompose_inclusion, LinearMap.id_apply]
        induction x using DirectSum.Decomposition.inductionOn (B n).grade with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | homogeneous x =>
          rw [stageDecompose_of_mem hf x.2]
          exact DirectSum.coeLinearMap_of _ _ _)
      (DirectSum.linearMap_ext _ fun m ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
        obtain ⟨n, x, hx', rfl⟩ := hx
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        exact (congrArg (colimitDecompose hf) (DirectSum.coeLinearMap_of _ _ _)).trans
          (stageDecompose_of_mem hf hx'))
  one_mem := ⟨0, 1, SetLike.GradedOne.one_mem, map_one _⟩
  mul_mem := by
    rintro m m' _ _ ⟨n, x, hx, rfl⟩ ⟨k, y, hy, rfl⟩
    refine ⟨max n k, _, SetLike.mul_mem_graded (chainMap_mem_grade hf (le_max_left n k) hx)
      (chainMap_mem_grade hf (le_max_right n k) hy), ?_⟩
    rw [map_mul, colimitInclusion_chainMap, colimitInclusion_chainMap]

/-- Two homogeneous elements of the colimit come from homogeneous elements of one stage. -/
theorem exists_colimitInclusion_eq₂ {m m' : ℕ} {x y : ColimitCarrier B f}
    (hx : x ∈ colimitGrade B f hf m) (hy : y ∈ colimitGrade B f hf m') :
    ∃ n, ∃ x' ∈ (B n).grade m, ∃ y' ∈ (B n).grade m', colimitInclusion B f n x' = x ∧
      colimitInclusion B f n y' = y := by
  obtain ⟨n, x, hx, rfl⟩ := hx
  obtain ⟨k, y, hy, rfl⟩ := hy
  exact ⟨max n k, _, chainMap_mem_grade hf (le_max_left n k) hx, _,
    chainMap_mem_grade hf (le_max_right n k) hy, colimitInclusion_chainMap B f _ _,
    colimitInclusion_chainMap B f _ _⟩

/-- The colimit of a sequence of strictly graded-commutative differential graded algebras, along
homomorphisms which preserve the degrees, is strictly graded-commutative. -/
theorem isStrictlyGradedComm_colimit :
    haveI := colimitGradedAlgebra hf
    IsStrictlyGradedComm (colimitGrade B f hf) := by
  let := colimitGradedAlgebra hf
  constructor
  · intro m m' x y hx hy
    obtain ⟨n, x, hx', y, hy', rfl, rfl⟩ := exists_colimitInclusion_eq₂ hf hx hy
    rw [← map_mul, IsStrictlyGradedComm.graded_comm (𝒜 := (B n).grade) hx' hy', map_smul, map_mul]
  · rintro m _ ⟨n, x, hx, rfl⟩
    rw [← map_pow, IsStrictlyGradedComm.odd_sq_zero (𝒜 := (B n).grade) hx, map_zero]

variable (hd : ∀ n x, (B (n + 1)).differential (f n x) = f n ((B n).differential x))

/-- The differential of the colimit. -/
noncomputable def colimitDifferential : ColimitCarrier B f →ₗ[R] ColimitCarrier B f :=
  DirectLimit.Module.lift R ℕ _ (fun m k h ↦ chainMap B f m k h)
    (fun n ↦ (colimitInclusion B f n).toLinearMap ∘ₗ (B n).differential) fun _ _ h x ↦
      (congrArg _ (differential_chainMap hd h x)).trans (colimitInclusion_chainMap B f h _)

/-- The maps from the stages to the colimit commute with the differentials. -/
theorem colimitDifferential_inclusion (n : ℕ) (x : (B n).carrier) :
    colimitDifferential hd (colimitInclusion B f n x) =
      colimitInclusion B f n ((B n).differential x) :=
  rfl

/-- The colimit of a sequence of differential graded algebras, along homomorphisms which preserve
the degrees and commute with the differentials, is a differential graded algebra. -/
theorem isDifferentialGradedAlgebra_colimit :
    haveI := colimitGradedAlgebra hf
    IsDifferentialGradedAlgebra (colimitGrade B f hf) (colimitDifferential hd) := by
  let := colimitGradedAlgebra hf
  constructor
  · rintro _ ⟨n, x, hx, rfl⟩
    rw [colimitDifferential_inclusion,
      IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := (B n).grade) hx, map_zero]
  · rintro m _ ⟨n, x, hx, rfl⟩
    exact ⟨n, _, IsDifferentialGradedAlgebra.d_mem (𝒜 := (B n).grade) hx, rfl⟩
  · intro x
    obtain ⟨n, x, rfl⟩ := exists_colimitInclusion B f x
    rw [colimitDifferential_inclusion, colimitDifferential_inclusion,
      IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := (B n).grade), map_zero]
  · intro m m' x y hx hy
    obtain ⟨n, x, hx', y, hy', rfl, rfl⟩ := exists_colimitInclusion_eq₂ hf hx hy
    rw [← map_mul, colimitDifferential_inclusion, colimitDifferential_inclusion,
      colimitDifferential_inclusion, IsDifferentialGradedAlgebra.leibniz (𝒜 := (B n).grade) hx' hy',
      map_add, map_smul, map_mul, map_mul]

/-- **The colimit** of a sequence of strictly graded-commutative differential graded algebras. -/
noncomputable def colimit : StrictCommDGAlgebra.{u, v} R where
  carrier := ColimitCarrier B f
  grade := colimitGrade B f hf
  graded := colimitGradedAlgebra hf
  strict := isStrictlyGradedComm_colimit hf
  differential := colimitDifferential hd
  dga := isDifferentialGradedAlgebra_colimit hf hd

end Grading

end StrictCommDGAlgebra

end DividedPowers.TateResolution
