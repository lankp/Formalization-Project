/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.DifferentialGraded.Module.LeftOrthogonalClosedBasis

/-!
# Semi-free differential graded modules

Let `B` be a differential graded algebra over a commutative ring `R` and let `M` be a right
differential graded `B`-module, in AxiomMath's encoding (`DifferentialGradedModule`, Stacks 09JI).
Following [Avr98, §1.3], `M` is *semi-free* when it is bounded above and its underlying graded
`B`-module has a basis of homogeneous elements.  The gradings of AxiomMath are cohomological: the
homological degree `m` of [Avr98] is the degree `-m` here, so that the condition "bounded below" of
[Avr98] reads "bounded above".

This file defines semi-free modules and develops the coordinates of a homogeneous basis
`e : Λ → M` with degrees `deg : Λ → ℤ`: the coordinate isomorphism with `Λ →₀ B`, its behaviour on
homogeneous elements, and the `B`-linear map out of `M` with prescribed values on the basis,
together with the formula for its commutator with the differentials.

## Main definitions

* `DifferentialGradedModule.IsSemiFree`: the module is bounded above and has a homogeneous basis
  over the underlying graded algebra.
* `DifferentialGradedModule.basisSum`: the `B`-linear map `(Λ →₀ B) → M`, `c ↦ ∑ e l · c l`,
  attached to a family `e` of elements of `M`.
* `DifferentialGradedModule.basisRepr`: the coordinates `M ≃ (Λ →₀ B)` in a basis.
* `DifferentialGradedModule.basisLift`: the `B`-linear map `M → N` taking prescribed values on a
  basis of `M`.

## Main results

* `DifferentialGradedModule.basisRepr_decompose`: the coordinates of the component of degree `n`
  of `x` are the components of degree `n - deg l` of the coordinates of `x`.
* `DifferentialGradedModule.basisRepr_mem_grading`: the `l`-th coordinate of an element
  homogeneous of degree `n` is homogeneous of degree `n - deg l`.
* `DifferentialGradedModule.basisLift_mem_grading`: a map prescribed by a family `g` with `g l`
  of degree `deg l + k` raises degrees by `k`.
* `DifferentialGradedModule.d_basisLift`: for such a map `T`, the commutator
  `d ∘ T - (-1)^k T ∘ d` is the `B`-linear map prescribed by its values on the basis.

## Implementation notes

A right `B`-module is a module over `B.Aᵐᵒᵖ`, the action of `a` being `MulOpposite.op a • ·`, as
everywhere in AxiomMath's differential graded interface.  The map `basisSum` is the form on
finitely supported functions of AxiomMath's `DifferentialGradedModule.basisMap`, which is defined
on `⨁ _ : Λ, B.A` and needs decidable equality of the index type.

A basis is passed as the two conditions of `IsSemiFree.exists_basis`: the homogeneity
`∀ l, e l ∈ M.grading (deg l)` and the bijectivity of `basisSum M e`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §1.3.

## Tags

differential graded module, semi-free, basis
-/

@[expose] public section

universe u v w w' w'' w'''

open DirectSum

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, v} R}

/-- **Semi-free differential graded modules** [Avr98, §1.3]: the module `M` is bounded above
(its components of large degree vanish) and its underlying graded right `B`-module has a basis
`e : Λ → M` of homogeneous elements, `e l` of degree `deg l`: every element of `M` is uniquely a
finite sum `∑ e l · c l` with `c l ∈ B`.

Source statement: "A bounded below DG module $F$ over $A$ is semi-free if its underlying
$A^\natural$-module $F^\natural$ has a basis $\{e_\lambda\}_{\lambda\in\Lambda}$."  The
homological degree `m` of the source is the degree `-m` of the cohomological grading used here,
so "bounded below" is "bounded above". -/
class IsSemiFree (M : DifferentialGradedModule.{u, v, w} B) : Prop where
  /-- The components of large degree vanish. -/
  exists_forall_grading_eq_bot : ∃ N : ℤ, ∀ k : ℤ, N < k → M.grading k = ⊥
  /-- The underlying graded module has a basis of homogeneous elements. -/
  exists_basis : ∃ (Λ : Type w) (deg : Λ → ℤ) (e : Λ → M.M), (∀ l, e l ∈ M.grading (deg l)) ∧
    Function.Bijective fun c : Λ →₀ B.A ↦ c.sum fun l a ↦ MulOpposite.op a • e l

section basisSum

variable {Λ : Type w'} (M : DifferentialGradedModule.{u, v, w} B) (e : Λ → M.M)

/-- The right `B`-linear map `(Λ →₀ B) → M`, `c ↦ ∑ e l · c l`, attached to a family `e` of
elements of a right differential graded `B`-module `M`. -/
noncomputable def basisSum : (Λ →₀ B.A) →ₗ[MulOpposite B.A] M.M :=
  Finsupp.lsum ℕ fun l ↦ rightMulMap (e l)

/-- The map `basisSum M e` sends `c` to `∑ e l · c l`. -/
theorem basisSum_apply (c : Λ →₀ B.A) :
    basisSum M e c = c.sum fun l a ↦ MulOpposite.op a • e l :=
  rfl

/-- The map `basisSum M e` sends the function supported at `l` with value `a` to `e l · a`. -/
@[simp]
theorem basisSum_single (l : Λ) (a : B.A) :
    basisSum M e (Finsupp.single l a) = MulOpposite.op a • e l :=
  Finsupp.lsum_single ℕ _ l a

/-- A module is semi-free exactly when it is bounded above and `basisSum M e` is bijective for
some family `e` of homogeneous elements. -/
theorem isSemiFree_iff {M : DifferentialGradedModule.{u, v, w} B} :
    M.IsSemiFree ↔ (∃ N : ℤ, ∀ k : ℤ, N < k → M.grading k = ⊥) ∧
      ∃ (Λ : Type w) (deg : Λ → ℤ) (e : Λ → M.M), (∀ l, e l ∈ M.grading (deg l)) ∧
        Function.Bijective (basisSum M e) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {M e}

/-- A combination `∑ g l · c l` of elements `g l` of degrees `deg l + k`, with `c l` of degree
`n - deg l`, is homogeneous of degree `n + k`. -/
theorem basisSum_mem_grading {deg : Λ → ℤ} {k n : ℤ} (he : ∀ l, e l ∈ M.grading (deg l + k))
    {c : Λ →₀ B.A} (hc : ∀ l, c l ∈ B.grading (n - deg l)) :
    basisSum M e c ∈ M.grading (n + k) :=
  Submodule.sum_mem _ fun l _ ↦
    mem_grading_congr (by ring) (M.smul_mem (deg l + k) (n - deg l) (e l) (c l) (he l) (hc l))

/-- The component of degree `n` of `e l · a`, for `e l` homogeneous of degree `deg l`, is
`e l · a'` with `a'` the component of degree `n - deg l` of `a`. -/
theorem decompose_smul_of_mem {deg : Λ → ℤ} (he : ∀ l, e l ∈ M.grading (deg l)) (l : Λ)
    (a : B.A) (n : ℤ) :
    (decompose M.grading (MulOpposite.op a • e l) n : M.M) =
      MulOpposite.op (decompose B.grading a (n - deg l) : B.A) • e l := by
  induction a using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | @homogeneous k a =>
    have hmem := M.smul_mem (deg l) k (e l) a (he l) a.2
    by_cases h : deg l + k = n
    · subst h
      rw [decompose_of_mem_same _ hmem, show deg l + k - deg l = k by ring,
        decompose_of_mem_same _ a.2]
    · rw [decompose_of_mem_ne _ hmem h, decompose_of_mem_ne _ a.2 (by lia), MulOpposite.op_zero,
        zero_smul]
  | add a b ha hb =>
    rw [MulOpposite.op_add, add_smul, decompose_add, DirectSum.add_apply, Submodule.coe_add, ha,
      hb, decompose_add, DirectSum.add_apply, Submodule.coe_add, MulOpposite.op_add, add_smul]

/-- The component of degree `n` of `∑ e l · c l`, for `e l` homogeneous of degree `deg l`, is
`∑ e l · c' l` with `c' l` the component of degree `n - deg l` of `c l`. -/
theorem decompose_basisSum {deg : Λ → ℤ} (he : ∀ l, e l ∈ M.grading (deg l)) (c : Λ →₀ B.A)
    (n : ℤ) :
    (decompose M.grading (basisSum M e c) n : M.M) = basisSum M e
      (c.sum fun l a ↦ Finsupp.single l (decompose B.grading a (n - deg l) : B.A)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hc, hc',
      Finsupp.sum_add_index' (by simp) (by simp [Finsupp.single_add]), map_add]
  | single l a =>
    rw [basisSum_single, decompose_smul_of_mem he, Finsupp.sum_single_index (by simp),
      basisSum_single]

end basisSum

section basisRepr

variable {Λ : Type w'} {M : DifferentialGradedModule.{u, v, w} B} {e : Λ → M.M}

/-- The coordinates in a basis `e` of the right `B`-module underlying `M`: the inverse of
`c ↦ ∑ e l · c l`. -/
noncomputable def basisRepr (hb : Function.Bijective (basisSum M e)) :
    M.M ≃ₗ[MulOpposite B.A] (Λ →₀ B.A) :=
  (LinearEquiv.ofBijective (basisSum M e) hb).symm

variable (hb : Function.Bijective (basisSum M e))

/-- An element is the combination of the basis elements given by its coordinates. -/
@[simp]
theorem basisSum_basisRepr (x : M.M) : basisSum M e (basisRepr hb x) = x :=
  (LinearEquiv.ofBijective (basisSum M e) hb).apply_symm_apply x

/-- The coordinates of `∑ e l · c l` are `c`. -/
@[simp]
theorem basisRepr_basisSum (c : Λ →₀ B.A) : basisRepr hb (basisSum M e c) = c :=
  (LinearEquiv.ofBijective (basisSum M e) hb).symm_apply_apply c

/-- The coordinates of `e l · a` are `a` at `l` and zero elsewhere. -/
theorem basisRepr_smul_basis (l : Λ) (a : B.A) :
    basisRepr hb (MulOpposite.op a • e l) = Finsupp.single l a := by
  rw [← basisSum_single, basisRepr_basisSum]

/-- The coordinates of the component of degree `n` of `x`, in a basis of homogeneous elements
`e l` of degrees `deg l`, are the components of degree `n - deg l` of the coordinates of `x`. -/
theorem basisRepr_decompose {deg : Λ → ℤ} (he : ∀ l, e l ∈ M.grading (deg l)) (x : M.M) (n : ℤ)
    (l : Λ) :
    basisRepr hb (decompose M.grading x n : M.M) l =
      (decompose B.grading (basisRepr hb x l) (n - deg l) : B.A) := by
  conv_lhs => rw [← basisSum_basisRepr hb x, decompose_basisSum he, basisRepr_basisSum]
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single l]
  · rw [Finsupp.single_eq_same]
  · exact fun l' _ hl' ↦ Finsupp.single_eq_of_ne' hl'
  · intro hl
    rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hl, decompose_zero,
      DirectSum.zero_apply, ZeroMemClass.coe_zero]

/-- In a basis of homogeneous elements `e l` of degrees `deg l`, the `l`-th coordinate of an
element homogeneous of degree `n` is homogeneous of degree `n - deg l`. -/
theorem basisRepr_mem_grading {deg : Λ → ℤ} (he : ∀ l, e l ∈ M.grading (deg l)) {n : ℤ}
    {x : M.M} (hx : x ∈ M.grading n) (l : Λ) : basisRepr hb x l ∈ B.grading (n - deg l) := by
  have h := basisRepr_decompose hb he x n l
  rw [decompose_of_mem_same _ hx] at h
  rw [h]
  exact SetLike.coe_mem _

/-- If the algebra vanishes in positive degrees, the coordinates of an element homogeneous of
degree `n` are supported on the basis elements of degree at least `n`. -/
theorem le_deg_of_basisRepr_ne_zero (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥) {deg : Λ → ℤ}
    (he : ∀ l, e l ∈ M.grading (deg l)) {n : ℤ} {x : M.M} (hx : x ∈ M.grading n) {l : Λ}
    (hl : basisRepr hb x l ≠ 0) : n ≤ deg l := by
  by_contra h
  have hmem := basisRepr_mem_grading hb he hx l
  rw [hB (n - deg l) (by lia), Submodule.mem_bot] at hmem
  exact hl hmem

/-- If `M` vanishes in degrees above `N`, the coordinates of every element are supported on the
basis elements of degree at most `N`. -/
theorem deg_le_of_basisRepr_ne_zero {N : ℤ} (hN : ∀ k : ℤ, N < k → M.grading k = ⊥)
    {deg : Λ → ℤ} (he : ∀ l, e l ∈ M.grading (deg l)) {x : M.M} {l : Λ}
    (hl : basisRepr hb x l ≠ 0) : deg l ≤ N := by
  by_contra h
  have hel : e l = 0 := by
    have hmem := he l
    rwa [hN (deg l) (by lia), Submodule.mem_bot] at hmem
  have h0 := basisRepr_smul_basis hb l (basisRepr hb x l)
  rw [hel, smul_zero, map_zero] at h0
  exact hl (by simpa using (DFunLike.congr_fun h0 l).symm)

/-- If the algebra vanishes in positive degrees and `M` vanishes in degrees above `N`, the
differential of a basis element `e l` is a combination of basis elements `e l'` with
`deg l < deg l' ≤ N`. -/
theorem deg_lt_of_basisRepr_d_basis_ne_zero (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥) {N : ℤ}
    (hN : ∀ k : ℤ, N < k → M.grading k = ⊥) {deg : Λ → ℤ} (he : ∀ l, e l ∈ M.grading (deg l))
    {l l' : Λ} (h : basisRepr hb (M.d (e l)) l' ≠ 0) : deg l < deg l' ∧ deg l' ≤ N :=
  ⟨Int.lt_of_add_one_le (le_deg_of_basisRepr_ne_zero hb hB he (M.d_mem _ _ (he l)) h),
    deg_le_of_basisRepr_ne_zero hb hN he h⟩

end basisRepr

section basisLift

variable {Λ : Type w'} {M : DifferentialGradedModule.{u, v, w} B} {e : Λ → M.M}
  {N : DifferentialGradedModule.{u, v, w''} B} (hb : Function.Bijective (basisSum M e))

/-- The right `B`-linear map `M → N` taking the values `g l` on the elements `e l` of a basis of
the right `B`-module underlying `M`. -/
noncomputable def basisLift (g : Λ → N.M) : M.M →ₗ[MulOpposite B.A] N.M :=
  basisSum N g ∘ₗ (basisRepr hb).toLinearMap

/-- The map prescribed by `g` on a basis sends `x` to `∑ g l · c l`, for `c` the coordinates of
`x`. -/
theorem basisLift_apply (g : Λ → N.M) (x : M.M) :
    basisLift hb g x = basisSum N g (basisRepr hb x) :=
  rfl

/-- The map prescribed by `g` on a basis sends `∑ e l · c l` to `∑ g l · c l`. -/
@[simp]
theorem basisLift_basisSum (g : Λ → N.M) (c : Λ →₀ B.A) :
    basisLift hb g (basisSum M e c) = basisSum N g c := by
  rw [basisLift_apply, basisRepr_basisSum]

/-- The map prescribed by `g` on a basis sends `e l · a` to `g l · a`. -/
theorem basisLift_smul_basis (g : Λ → N.M) (l : Λ) (a : B.A) :
    basisLift hb g (MulOpposite.op a • e l) = MulOpposite.op a • g l := by
  rw [← basisSum_single, basisLift_basisSum, basisSum_single]

/-- The map prescribed by `g` on a basis sends `e l` to `g l`. -/
@[simp]
theorem basisLift_basis (g : Λ → N.M) (l : Λ) : basisLift hb g (e l) = g l := by
  simpa using basisLift_smul_basis hb g l 1

/-- The map prescribed on a basis by the basis itself is the identity. -/
@[simp]
theorem basisLift_self (x : M.M) : basisLift hb e x = x :=
  basisSum_basisRepr hb x

/-- The value at `x` of the map prescribed by `g` on a basis depends only on the `g l` for which
the `l`-th coordinate of `x` is nonzero. -/
theorem basisLift_congr {g g' : Λ → N.M} {x : M.M}
    (h : ∀ l, basisRepr hb x l ≠ 0 → g l = g' l) : basisLift hb g x = basisLift hb g' x :=
  Finsupp.sum_congr fun l hl ↦ congrArg (rightMulMap · _) (h l (Finsupp.mem_support_iff.mp hl))

/-- The map prescribed on a basis by the zero family is zero. -/
@[simp]
theorem basisLift_zero (x : M.M) : basisLift hb (fun _ ↦ (0 : N.M)) x = 0 := by
  simp [basisLift_apply, basisSum_apply]

/-- The map prescribed on a basis by a difference of two families is the difference of the maps
prescribed by the families. -/
theorem basisLift_sub (g g' : Λ → N.M) (x : M.M) :
    basisLift hb (fun l ↦ g l - g' l) x = basisLift hb g x - basisLift hb g' x := by
  simp only [basisLift_apply, basisSum_apply, smul_sub]
  exact Finsupp.sum_sub

/-- A homomorphism of differential graded modules, applied after the map prescribed by `g` on a
basis, is the map prescribed by the images of the `g l`. -/
theorem Hom.toFun_basisLift {P : DifferentialGradedModule.{u, v, w'''} B} (f : Hom N P)
    (g : Λ → N.M) (x : M.M) :
    f.toFun (basisLift hb g x) = basisLift hb (fun l ↦ f.toFun (g l)) x := by
  rw [basisLift_apply, basisLift_apply, basisSum_apply, basisSum_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun l _ ↦ f.map_smul _ _

/-- A homomorphism of differential graded modules out of `M` is the map prescribed by its values
on a basis. -/
theorem Hom.basisLift_toFun (f : Hom M N) (x : M.M) :
    basisLift hb (fun l ↦ f.toFun (e l)) x = f.toFun x := by
  rw [← f.toFun_basisLift hb, basisLift_self]

/-- A map prescribed on a basis of homogeneous elements `e l` of degrees `deg l` by elements
`g l` of degrees `deg l + k` raises degrees by `k`. -/
theorem basisLift_mem_grading {deg : Λ → ℤ} (he : ∀ l, e l ∈ M.grading (deg l)) {g : Λ → N.M}
    {k : ℤ} (hg : ∀ l, g l ∈ N.grading (deg l + k)) {n : ℤ} {x : M.M} (hx : x ∈ M.grading n) :
    basisLift hb g x ∈ N.grading (n + k) :=
  basisSum_mem_grading hg fun l ↦ basisRepr_mem_grading hb he hx l

/-- **The commutator with the differentials of a map prescribed on a basis.**  Let `T` be the
`B`-linear map taking the values `g l`, of degrees `deg l + k`, on a basis of homogeneous elements
`e l` of degrees `deg l`.  Then `d ∘ T - (-1)^k T ∘ d` is the `B`-linear map taking the values
`d (g l) - (-1)^k T (d (e l))` on the basis. -/
theorem d_basisLift {deg : Λ → ℤ} (he : ∀ l, e l ∈ M.grading (deg l)) {g : Λ → N.M} {k : ℤ}
    (hg : ∀ l, g l ∈ N.grading (deg l + k)) (x : M.M) :
    N.d (basisLift hb g x) = (k.negOnePow : ℤ) • basisLift hb g (M.d x) +
      basisLift hb (fun l ↦ N.d (g l) - (k.negOnePow : ℤ) • basisLift hb g (M.d (e l))) x := by
  obtain ⟨c, rfl⟩ := hb.2 x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    simp only [map_add, smul_add] at hc hc' ⊢
    rw [hc, hc']
    abel
  | single l a =>
    rw [basisSum_single, basisLift_smul_basis, basisLift_smul_basis,
      leibniz_apply N _ _ (hg l), leibniz_apply M _ _ (he l), map_add, map_zsmul,
      basisLift_smul_basis, map_smul, Int.negOnePow_add, Units.val_mul, mul_smul, smul_sub,
      smul_add, smul_comm (MulOpposite.op a) (k.negOnePow : ℤ),
      smul_comm (k.negOnePow : ℤ) ((deg l).negOnePow : ℤ)]
    abel

end basisLift

end DifferentialGradedModule
