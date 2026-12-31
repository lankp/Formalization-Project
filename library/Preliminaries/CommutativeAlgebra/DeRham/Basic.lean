/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DeRham/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan

/-!
# Alternating maps and base change

## Main results

* `isAlt_of_span_eq_top`: a bilinear map is alternating if it is so on the elements of an additively
  closed set of generators.
* `exists_alternatingMap`: an alternating map extends to a base change of the module.
* `isBaseChange_exteriorPower`: the exterior powers of a base change of a module are the base
  changes of its exterior powers.

## References

* [Stacks 0FKF](https://stacks.math.columbia.edu/tag/0FKF), the de Rham complex
* [Stacks 0FKG](https://stacks.math.columbia.edu/tag/0FKG), formula (26): the differentials
* [Stacks 07HY](https://stacks.math.columbia.edu/tag/07HY), descent along a quotient
* [Stacks 0H8Y](https://stacks.math.columbia.edu/tag/0H8Y), base change of the complex
* [Stacks 00RV](https://stacks.math.columbia.edu/tag/00RV), the degree-one case of base change,
  in Mathlib as `KaehlerDifferential.isBaseChange`
-/

@[expose] public section

open ExteriorAlgebra

/-! ### Base change of the de Rham complex -/

namespace DeRhamBaseChange

section IsAlt

variable {S N P : Type*} [CommSemiring S] [AddCommMonoid N] [Module S N]
  [AddCommMonoid P] [Module S P]

/-- A bilinear map that vanishes on the pairs `(x, x)` for `x` in an additively closed set of
generators is alternating. -/
lemma isAlt_of_span_eq_top {b : N →ₗ[S] N →ₗ[S] P} {s : AddSubmonoid N}
    (hs : Submodule.span S (s : Set N) = ⊤) (h : ∀ x ∈ s, b x x = 0) : b.IsAlt := by
  have hanti : b + b.flip = 0 :=
    LinearMap.ext_on hs fun x hx ↦ LinearMap.ext_on hs fun y hy ↦ by
      have h0 := h (x + y) (add_mem hx hy)
      simp only [map_add, LinearMap.add_apply, h x hx, h y hy, zero_add, add_zero] at h0
      simpa [add_comm] using h0
  intro y
  have hy : y ∈ Submodule.span S (s : Set N) := hs ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add y z _ _ hy hz =>
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun hanti y) z
    simp only [map_add, LinearMap.add_apply, hy, hz, zero_add, add_zero]
    simpa [add_comm] using h0
  | smul a y _ hy => simp [hy]

end IsAlt

/-- Two distinct points can be carried to any two distinct points by a permutation. -/
lemma exists_perm_apply_eq {α : Type*} {i j k l : α} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm α, σ i = k ∧ σ j = l := by
  classical
  have hτi : Equiv.swap i k i = k := Equiv.swap_apply_left i k
  have hτj : Equiv.swap i k j ≠ k := fun h ↦ hij ((Equiv.swap i k).injective (hτi.trans h.symm))
  refine ⟨(Equiv.swap i k).trans (Equiv.swap (Equiv.swap i k j) l), ?_, ?_⟩
  · rw [Equiv.trans_apply, hτi]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτj) hkl
  · rw [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

section BaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]

variable {Q : Type*} [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower R S Q]

omit [Module R Q] [IsScalarTower R S Q] in
/-- Two `S`-multilinear maps on `N` agreeing on tuples from the image of `f` are equal. -/
lemma multilinearMap_ext {n : ℕ} {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    {β₁ β₂ : MultilinearMap S (fun _ : Fin n ↦ N) Q}
    (h : ∀ v : Fin n → M, (β₁ fun i ↦ f (v i)) = β₂ fun i ↦ f (v i)) : β₁ = β₂ :=
  MultilinearMap.ext_of_span_eq_top (γ := fun _ ↦ M) (g := fun _ m ↦ f m)
    (fun _ ↦ by simpa using IsBaseChange.span_range_eq_top hf) h

/-- An `R`-multilinear map on `M` extends to an `S`-multilinear map on the base change `N`,
one slot at a time: the extension in `n + 1` slots is the `S`-linear extension of the map
sending `x : M` to the extension of `α.curryLeft x`. -/
lemma exists_multilinearMap {n : ℕ} {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (α : MultilinearMap R (fun _ : Fin n ↦ M) Q) :
    ∃ β : MultilinearMap S (fun _ : Fin n ↦ N) Q,
      ∀ v : Fin n → M, (β fun i ↦ f (v i)) = α v := by
  induction n with
  | zero =>
    refine ⟨MultilinearMap.constOfIsEmpty S _ (α 0), fun v ↦ ?_⟩
    simp [Subsingleton.elim (0 : Fin 0 → M) v]
  | succ n ih =>
    have : IsScalarTower R S (MultilinearMap S (fun _ : Fin n ↦ N) Q) :=
      ⟨fun r s β ↦ by ext v; exact smul_assoc r s (β v)⟩
    choose F hF using fun x : M ↦ ih (α.curryLeft x)
    let F' : M →ₗ[R] MultilinearMap S (fun _ : Fin n ↦ N) Q :=
      { toFun := F
        map_add' := fun x y ↦ multilinearMap_ext hf fun v ↦ by
          simp only [hF, add_apply, MultilinearMap.curryLeft_apply]
          exact MultilinearMap.cons_add α v x y
        map_smul' := fun r x ↦ multilinearMap_ext hf fun v ↦ by
          simp only [hF, smul_apply, MultilinearMap.curryLeft_apply]
          exact MultilinearMap.cons_smul α v r x }
    refine ⟨LinearMap.uncurryLeft (M := fun _ : Fin (n + 1) ↦ N) (hf.lift F'), fun v ↦ ?_⟩
    have h1 : LinearMap.uncurryLeft (M := fun _ : Fin (n + 1) ↦ N) (hf.lift F')
        (fun i ↦ f (v i)) = F (v 0) (fun i ↦ f (v i.succ)) := by
      exact DFunLike.congr_fun (hf.lift_eq F' (v 0)) _
    rw [h1, hF, MultilinearMap.curryLeft_apply]
    exact congrArg α (Fin.cons_self_tail v)

omit [IsScalarTower R S Q] in
/-- The multilinear extension to a base change of an alternating map vanishes on families whose
first two entries agree. -/
lemma extension_eq_zero_of_zero_eq_one {m : ℕ} {f : M →ₗ[R] N}
    (hf : IsBaseChange S f) (α : M [⋀^Fin (m + 2)]→ₗ[R] Q)
    (β : MultilinearMap S (fun _ : Fin (m + 2) ↦ N) Q)
    (hβ : ∀ v : Fin (m + 2) → M, (β fun i ↦ f (v i)) = α v)
    (u : Fin (m + 2) → N) (hu : u 0 = u 1) : β u = 0 := by
  set b : N →ₗ[S] N →ₗ[S] MultilinearMap S (fun _ : Fin m ↦ N) Q :=
    (multilinearCurryLeftEquiv S (fun _ : Fin (m + 1) ↦ N) Q).toLinearMap ∘ₗ β.curryLeft
  have hb : ∀ (y z : N) (v : Fin m → N), b y z v = β (Fin.cons y (Fin.cons z v)) :=
    fun _ _ _ ↦ rfl
  have halt : b.IsAlt := by
    refine isAlt_of_span_eq_top (s := (LinearMap.range f).toAddSubmonoid)
      (by simpa [LinearMap.coe_range] using IsBaseChange.span_range_eq_top hf) ?_
    rintro _ ⟨x, rfl⟩
    refine multilinearMap_ext hf fun v ↦ ?_
    have hvec : (Fin.cons (f x) (Fin.cons (f x) fun i ↦ f (v i)) : Fin (m + 2) → N)
        = fun i ↦ f ((Fin.cons x (Fin.cons x v) : Fin (m + 2) → M) i) := by
      simp only [← Function.comp_def, Fin.comp_cons]
    rw [hb, hvec, hβ, zero_apply]
    exact α.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by simp)
  have hvec : (Fin.cons (u 0) (Fin.cons (u 1) (Fin.tail (Fin.tail u))) : Fin (m + 2) → N) = u := by
    rw [show u 1 = Fin.tail u 0 by simp [Fin.tail], Fin.cons_self_tail, Fin.cons_self_tail]
  rw [← hvec, ← hu, ← hb, halt.self_eq_zero, zero_apply]

/-- An alternating map on `M` extends to an alternating map on a base change of `M`. -/
lemma exists_alternatingMap {n : ℕ} {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (α : M [⋀^Fin n]→ₗ[R] Q) :
    ∃ β : N [⋀^Fin n]→ₗ[S] Q, ∀ v : Fin n → M, (β fun i ↦ f (v i)) = α v := by
  obtain ⟨β, hβ⟩ := exists_multilinearMap hf α.toMultilinearMap
  refine ⟨{ β with map_eq_zero_of_eq' := ?_ }, hβ⟩
  intro u i j hu hij
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
    have hi := i.isLt
    have hj := j.isLt
    have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    exact ⟨n - 2, by lia⟩
  obtain ⟨σ, hσi, hσj⟩ := exists_perm_apply_eq hij (show (0 : Fin (m + 2)) ≠ 1 by simp)
  have hi' : σ.symm 0 = i := by rw [← hσi, Equiv.symm_apply_apply]
  have hj' : σ.symm 1 = j := by rw [← hσj, Equiv.symm_apply_apply]
  have key := extension_eq_zero_of_zero_eq_one hf (α.domDomCongr σ) (β.domDomCongr σ)
    (fun v ↦ hβ fun i ↦ v (σ i)) (u ∘ σ.symm) (by simp only [Function.comp_apply, hi', hj', hu])
  rw [MultilinearMap.domDomCongr_apply] at key
  simpa [Equiv.symm_apply_apply] using key

/-- Taking exterior powers commutes with base change: a map `Φ` in degree `n` compatible with
`ιMulti` and with a base change `f` in degree one is itself a base change. -/
lemma isBaseChange_exteriorPower {n : ℕ} {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (Φ : ⋀[R]^n M →ₗ[R] ⋀[S]^n N)
    (hΦ : ∀ v : Fin n → M, Φ (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n fun i ↦ f (v i)) :
    IsBaseChange S Φ := by
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g ↦ ?_
  let _ := Module.addCommMonoidToAddCommGroup S (M := Q)
  obtain ⟨β, hβ⟩ := exists_alternatingMap hf (exteriorPower.alternatingMapLinearEquiv.symm g)
  refine ⟨exteriorPower.alternatingMapLinearEquiv β, ?_, fun g' hg' ↦ ?_⟩
  · refine exteriorPower.linearMap_ext ?_
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp,
      LinearMap.coe_restrictScalars, Function.comp_apply, hΦ,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, hβ,
      exteriorPower.alternatingMapLinearEquiv_symm_apply]
  · refine LinearMap.ext_on
      (exteriorPower.ιMulti_span_of_span (R := S) (n := n) (M := N)
        (IsBaseChange.span_range_eq_top hf)) ?_
    rintro _ ⟨a, ha, rfl⟩
    choose v hv using fun i ↦ ha (Set.mem_range_self i)
    rw [show a = fun i ↦ f (v i) from funext fun i ↦ (hv i).symm,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, hβ,
      exteriorPower.alternatingMapLinearEquiv_symm_apply, ← hΦ]
    exact LinearMap.congr_fun hg' _

end BaseChange

end DeRhamBaseChange
