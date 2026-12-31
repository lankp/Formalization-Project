/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Descent/FiniteTensorDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Descent of an element along a finite faithfully flat family

Let `A` be faithfully flat over `R`. An element of `A ⊗[R] N` comes from `N` if and only if it is a
*cocycle*: its two images in `A ⊗ A ⊗ N` agree.

## Main results

* `Module.Descent.exists_tmul_one_eq_of_cocycle`: this statement.
* `Module.Descent.exists_forall_tmul_one_eq_of_cocycle`: the same for a finite family of algebras
  with faithfully flat product.
* `Module.Descent.tmul_one_eq_lTensor_mk_of_pushout`: the cocycle condition in a ring isomorphic to
  `A ⊗[R] B`.
* `Module.Descent.existsUnique_forall_tmul_one_eq`: elements of the `A i ⊗[R] N` that agree on the
  double overlaps come from a unique element of `N`.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open TensorProduct

universe u v w

namespace Module.Descent

/-- If the two images of `x` in `A ⊗[R] (A ⊗[R] N)` agree then `x = 1 ⊗ₜ n` for some `n : N`. -/
theorem exists_tmul_one_eq_of_cocycle
    (R : Type u) (A : Type v) (N : Type w)
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup N] [Module R N]
    [Module.FaithfullyFlat R A]
    (x : A ⊗[R] N)
    (hx : (1 : A) ⊗ₜ[R] x =
      (LinearMap.lTensor A (TensorProduct.mk R A N 1)) x) :
    ∃ n : N, (1 : A) ⊗ₜ[R] n = x := by
  let i : N →ₗ[R] A ⊗[R] N := TensorProduct.mk R A N 1
  let P := LinearMap.range i
  let q := P.mkQ
  have hz : q.comp i = 0 := by
    ext n
    exact (Submodule.Quotient.mk_eq_zero P).mpr ⟨n, rfl⟩
  have hqx : (1 : A) ⊗ₜ[R] q x = 0 := by
    simpa only [LinearMap.lTensor_tmul, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, hz, LinearMap.lTensor_zero, LinearMap.zero_apply]
      using (show (1 : A) ⊗ₜ[R] q x = (LinearMap.lTensor A q) ((LinearMap.lTensor A i) x) from
        congrArg (LinearMap.lTensor A q) hx)
  exact (Submodule.Quotient.mk_eq_zero P).mp
    ((Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := A) (M := _))
      (by simpa using hqx) : q x = 0)

section Pi

variable {R I M : Type*} {A : I → Type*} [CommRing R] [Finite I] [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] [AddCommGroup M] [Module R M]

omit [Finite I] in
private lemma piLeft_apply [Fintype I] [DecidableEq I] (x : (∀ i, A i) ⊗[R] M) (i : I) :
    TensorProduct.piLeft R M A x i = (LinearMap.proj i).rTensor M x := by
  have : LinearMap.proj i ∘ₗ (TensorProduct.piLeft R M A).toLinearMap =
      (LinearMap.proj i).rTensor M := TensorProduct.ext' fun a m ↦ by simp [TensorProduct.piLeft]
  exact LinearMap.congr_fun this x

/-- An element of `(∏ A i) ⊗[R] M` is determined by its images in the `A i ⊗[R] M`. -/
private lemma eq_of_forall_rTensor_proj {x y : (∀ i, A i) ⊗[R] M}
    (h : ∀ i, (LinearMap.proj (R := R) (φ := A) i).rTensor M x = (LinearMap.proj i).rTensor M y) :
    x = y := by
  classical
  let _ := Fintype.ofFinite I
  exact (TensorProduct.piLeft R M A).injective <| funext fun i ↦ by
    rw [piLeft_apply, piLeft_apply, h]

/-- An element of `(∏ A i) ⊗[R] ((∏ A i) ⊗[R] M)` is determined by its images in the
`A i ⊗[R] (A j ⊗[R] M)`. -/
private lemma eq_of_forall_map_proj {x y : (∀ i, A i) ⊗[R] ((∀ i, A i) ⊗[R] M)}
    (h : ∀ i j, TensorProduct.map (LinearMap.proj (R := R) (φ := A) i)
        ((LinearMap.proj (R := R) (φ := A) j).rTensor M) x =
      TensorProduct.map (LinearMap.proj i) ((LinearMap.proj j).rTensor M) y) :
    x = y := by
  refine eq_of_forall_rTensor_proj fun i ↦ (TensorProduct.leftComm R _ _ _).injective <|
    eq_of_forall_rTensor_proj fun j ↦ (TensorProduct.leftComm R _ _ _).injective ?_
  have hL : ((TensorProduct.leftComm R (A j) (A i) M).toLinearMap ∘ₗ
        (LinearMap.proj (R := R) (φ := A) j).rTensor _) ∘ₗ
      ((TensorProduct.leftComm R (A i) (∀ i, A i) M).toLinearMap ∘ₗ
        (LinearMap.proj (R := R) (φ := A) i).rTensor _) =
      TensorProduct.map (LinearMap.proj i) ((LinearMap.proj j).rTensor M) :=
    TensorProduct.ext_threefold' fun _ _ _ ↦ rfl
  exact ((LinearMap.congr_fun hL x).trans (h i j)).trans (LinearMap.congr_fun hL y).symm

end Pi

/-- A cocycle for a finite family of algebras whose product is faithfully flat comes from `N`:
if the two images of `x i` and `x j` in `A i ⊗[R] (A j ⊗[R] N)` agree for all `i, j`, then all
the `x i` are the images of one element of `N`. -/
theorem exists_forall_tmul_one_eq_of_cocycle
    (R : Type u) (I : Type v) (A : I → Type w) (N : Type*)
    [CommRing R] [Finite I] [∀ i, CommRing (A i)]
    [∀ i, Algebra R (A i)] [AddCommGroup N] [Module R N]
    [Module.FaithfullyFlat R (∀ i, A i)]
    (x : ∀ i, A i ⊗[R] N)
    (hx : ∀ i j, (1 : A i) ⊗ₜ[R] x j =
      LinearMap.lTensor (A i) (TensorProduct.mk R (A j) N 1) (x i)) :
    ∃ n : N, ∀ i, (1 : A i) ⊗ₜ[R] n = x i := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨z, rfl⟩ : ∃ z : (∀ i, A i) ⊗[R] N, (fun i ↦ (LinearMap.proj i).rTensor N z) = x :=
    ⟨(TensorProduct.piLeft R N A).symm x, funext fun i ↦ by
      rw [← piLeft_apply, LinearEquiv.apply_symm_apply]⟩
  have h : (1 : ∀ i, A i) ⊗ₜ[R] z = (TensorProduct.mk R (∀ i, A i) N 1).lTensor (∀ i, A i) z :=
    eq_of_forall_map_proj fun i j ↦ (hx i j).trans <| by
      have h : (TensorProduct.mk R (A j) N 1).lTensor (A i) ∘ₗ (LinearMap.proj i).rTensor N =
          TensorProduct.map (LinearMap.proj i) ((LinearMap.proj j).rTensor N) ∘ₗ
            (TensorProduct.mk R (∀ i, A i) N 1).lTensor (∀ i, A i) :=
        TensorProduct.ext' fun _ _ ↦ rfl
      exact LinearMap.congr_fun h z
  obtain ⟨n, rfl⟩ := exists_tmul_one_eq_of_cocycle R (∀ i, A i) N z h
  exact ⟨n, fun i ↦ rfl⟩

/-- An agreement of the two images of `x : A ⊗[R] N` and `y : B ⊗[R] N` in `P ⊗[R] N`, for a ring
`P` `R`-linearly identified with `A ⊗[R] B` compatibly with the two algebra maps, is exactly the
cocycle condition relating `x` and `y`. -/
theorem tmul_one_eq_lTensor_mk_of_pushout
    (R A B P N : Type*) [CommRing R] [CommRing A] [CommRing B] [CommRing P]
    [Algebra R A] [Algebra R B] [Algebra R P]
    [AddCommGroup N] [Module R N]
    (eP : A ⊗[R] B ≃ₗ[R] P) (l : A →ₐ[R] P) (r : B →ₐ[R] P)
    (heP : ∀ a b, eP (a ⊗ₜ[R] b) = l a * r b)
    (x : A ⊗[R] N) (y : B ⊗[R] N)
    (h : TensorProduct.map l.toLinearMap LinearMap.id x =
      TensorProduct.map r.toLinearMap LinearMap.id y) :
    (1 : A) ⊗ₜ[R] y = LinearMap.lTensor A (TensorProduct.mk R B N 1) x := by
  let e := (TensorProduct.assoc R A B N).symm.trans
    (TensorProduct.congr eP (LinearEquiv.refl R N))
  apply e.injective
  have hy : e.toLinearMap ∘ₗ TensorProduct.mk R A (B ⊗[R] N) 1 =
      TensorProduct.map r.toLinearMap LinearMap.id :=
    TensorProduct.ext' fun b n ↦ by simp [e, heP]
  have hx : e.toLinearMap ∘ₗ LinearMap.lTensor A (TensorProduct.mk R B N 1) =
      TensorProduct.map l.toLinearMap LinearMap.id :=
    TensorProduct.ext' fun a n ↦ by simp [e, heP]
  exact (LinearMap.congr_fun hy y).trans (h.symm.trans (LinearMap.congr_fun hx x).symm)

/-- A family of elements `x i : A i ⊗[R] N` whose images agree in the rings `P i j` of the double
overlaps comes from a unique element of `N`. -/
theorem existsUnique_forall_tmul_one_eq
    (R : Type u) (I : Type v) (A : I → Type w) (N : Type*)
    [CommRing R] [Finite I] [∀ i, CommRing (A i)]
    [∀ i, Algebra R (A i)] [AddCommGroup N] [Module R N]
    [Module.FaithfullyFlat R (∀ i, A i)]
    (P : I → I → Type*) [∀ i j, CommRing (P i j)]
    [∀ i j, Algebra R (P i j)]
    (eP : ∀ i j, A i ⊗[R] A j ≃ₗ[R] P i j)
    (l : ∀ i j, A i →ₐ[R] P i j) (r : ∀ i j, A j →ₐ[R] P i j)
    (heP : ∀ i j a b, eP i j (a ⊗ₜ[R] b) = l i j a * r i j b)
    (x : ∀ i, A i ⊗[R] N)
    (hx : ∀ i j,
      TensorProduct.map (l i j).toLinearMap LinearMap.id (x i) =
      TensorProduct.map (r i j).toLinearMap LinearMap.id (x j)) :
    ∃! n : N, ∀ i, (1 : A i) ⊗ₜ[R] n = x i := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨n, hn⟩ := exists_forall_tmul_one_eq_of_cocycle R I A N x
    (fun i j ↦ tmul_one_eq_lTensor_mk_of_pushout R (A i) (A j) (P i j) N
      (eP i j) (l i j) (r i j) (heP i j) _ _ (hx i j))
  refine ⟨n, hn, fun n' hn' ↦ ?_⟩
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := ∀ i, A i) N
  apply (TensorProduct.piLeft R N A).injective
  funext i
  simpa [TensorProduct.piLeft, TensorProduct.piRight] using (hn' i).trans (hn i).symm

end Module.Descent
