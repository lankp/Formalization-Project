/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FinitePresentation/ModuleDescent/LinearMapDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.ModuleColimit
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descent of linear maps along a directed colimit of rings

Let `R = colim_i R_i` be a directed colimit of `A`-algebras and let `M`, `N` be `A`-modules.

## Main results

* `exists_baseChange_lift`: if `N` is finitely presented, every `R`-linear map `N ⊗_A R → M ⊗_A R`
  is the base change of an `R_i`-linear map for some `i`.
* `exists_baseChange_bijective`: if `M` is finite, `N` is finitely presented and `u : M → N` is an
  isomorphism over `R`, then it is one over some `R_i`.
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace DCAG.FinitePresentation.ColimitDescent

/-- `transMod` composes along `i ≤ j ≤ k`. -/
private theorem transMod_transMod {A : Type*} [CommRing A] {ι : Type*} [Preorder ι]
    {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
    (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j) (htrans : TransitionSystem φ) {P : Type*}
    [AddCommGroup P] [Module A P] {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (w : (R i) ⊗[A] P) :
    transMod φ P hjk (transMod φ P hij w) = transMod φ P (le_trans hij hjk) w := by
  induction w using TensorProduct.inductionOn with
  | tmul r m => simp only [transMod_tmul, htrans.trans hij hjk r]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `canonMod` is unchanged by composing with a transition map. -/
private theorem canonMod_transMod {A : Type*} [CommRing A] {ι : Type*} [Preorder ι]
    {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {S : Type*} [CommRing S]
    [Algebra A S] (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j) (ψ : ∀ i, R i →ₐ[A] S)
    (hcocone : IsCoconeAlg φ ψ) {P : Type*} [AddCommGroup P] [Module A P] {i j : ι} (hij : i ≤ j)
    (w : (R i) ⊗[A] P) :
    canonMod ψ P j (transMod φ P hij w) = canonMod ψ P i w := by
  induction w using TensorProduct.inductionOn with
  | tmul r m => simp only [transMod_tmul, canonMod_tmul, hcocone hij r]
  | add x y hx hy => simp only [map_add, hx, hy]

section Statements

variable {A : Type*} [CommRing A]
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
variable {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
variable {S : Type*} [CommRing S] [Algebra A S]
variable (φ : ∀ ⦃i j : ι⦄, i ≤ j → R i →ₐ[A] R j)
variable (ψ : ∀ i, R i →ₐ[A] S)

/-- Two `A`-linear maps from a finite module into `R i ⊗ Q` that agree after `canonMod` agree
after some transition map, and after every later one. -/
private theorem exists_transMod_eq_of_canonMod_eq (htrans : TransitionSystem φ)
    {P Q : Type*} [AddCommGroup P] [Module A P] [Module.Finite A P] [AddCommGroup Q]
    [Module A Q] (hcolim : IsModuleColimit φ ψ Q) (i : ι) (f g : P →ₗ[A] (R i) ⊗[A] Q)
    (h : ∀ p, canonMod ψ Q i (f p) = canonMod ψ Q i (g p)) :
    ∃ (j₀ : ι) (h₀ : i ≤ j₀), ∀ (j : ι) (hj : j₀ ≤ j) (p : P),
      transMod φ Q (h₀.trans hj) (f p) = transMod φ Q (h₀.trans hj) (g p) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := P)
  have hmono : ∀ ⦃j k : ι⦄, j ≤ k → ∀ p,
      (∃ hij : i ≤ j, transMod φ Q hij (f p) = transMod φ Q hij (g p)) →
        ∃ hik : i ≤ k, transMod φ Q hik (f p) = transMod φ Q hik (g p) :=
    fun j k hjk p ⟨hij, hz⟩ ↦ ⟨hij.trans hjk, by
      rw [← transMod_transMod φ htrans hij hjk, ← transMod_transMod φ htrans hij hjk, hz]⟩
  classical
  obtain ⟨j₀, hj₀⟩ := exists_forall_one_tmul_eq _ hmono s fun p _ ↦
    hcolim.exists_eq_of_canonMod_eq i _ _ (h p)
  obtain ⟨k, hik, hj₀k⟩ := directed_of (· ≤ ·) i j₀
  refine ⟨k, hik, fun j hj p ↦ ?_⟩
  refine LinearMap.congr_fun (LinearMap.ext_on (f := transMod φ Q (hik.trans hj) ∘ₗ f)
    (g := transMod φ Q (hik.trans hj) ∘ₗ g) hs fun p hp ↦ ?_) p
  exact (hmono (hj₀k.trans hj) p (hj₀ p hp)).choose_spec

/-- A linear map from a finite free module to `S ⊗ M` factors through some `R i ⊗ M`. -/
private theorem exists_canonMod_comp_eq_of_free (hcocone : IsCoconeAlg φ ψ)
    (hcolim : IsModuleColimit φ ψ M) {n : ℕ} (f : (Fin n → A) →ₗ[A] S ⊗[A] M) :
    ∃ (i : ι) (g : (Fin n → A) →ₗ[A] R i ⊗[A] M), canonMod ψ M i ∘ₗ g = f := by
  choose i y hy using fun k ↦ hcolim.jointly_surjective (f (Pi.basisFun A (Fin n) k))
  obtain ⟨j, hj⟩ := Finite.exists_le i
  refine ⟨j, (Pi.basisFun A (Fin n)).constr ℕ fun k ↦ transMod φ M (hj k) (y k),
    (Pi.basisFun A (Fin n)).ext fun k ↦ ?_⟩
  rw [LinearMap.comp_apply, Module.Basis.constr_basis, canonMod_transMod φ ψ hcocone, hy]

/-- A linear map from a finitely presented module to `S ⊗ M` factors through some `R i ⊗ M`. -/
theorem exists_canonMod_comp_eq (htrans : TransitionSystem φ) (hcocone : IsCoconeAlg φ ψ)
    (hcolim : IsModuleColimit φ ψ M) [Module.FinitePresentation A N] (f : N →ₗ[A] S ⊗[A] M) :
    ∃ (i : ι) (g : N →ₗ[A] R i ⊗[A] M), canonMod ψ M i ∘ₗ g = f := by
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin A N
  obtain ⟨i, c, hc⟩ := exists_canonMod_comp_eq_of_free φ ψ hcocone hcolim
    (f ∘ₗ e.symm.toLinearMap ∘ₗ K.mkQ)
  have : Module.Finite A K := .of_fg hK
  obtain ⟨j, hij, hj⟩ := exists_transMod_eq_of_canonMod_eq φ ψ htrans hcolim i (c ∘ₗ K.subtype) 0
    fun x ↦ (LinearMap.congr_fun hc x.1).trans (by simp [(Submodule.Quotient.mk_eq_zero K).2 x.2])
  have hle : K ≤ (transMod φ M hij ∘ₗ c).ker :=
    fun x hx ↦ (hj j le_rfl ⟨x, hx⟩).trans (map_zero _)
  refine ⟨j, K.liftQ _ hle ∘ₗ e.toLinearMap, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := K.mkQ_surjective (e x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hy, Submodule.mkQ_apply,
    Submodule.liftQ_apply, LinearMap.comp_apply, canonMod_transMod φ ψ hcocone]
  simpa [hy] using LinearMap.congr_fun hc y

/-- Let `N` be a finitely presented `A`-module. Every `R`-linear map `N ⊗_A R → M ⊗_A R` is the base
change of an `R_i`-linear map `N ⊗_A R_i → M ⊗_A R_i` for some `i`. -/
@[stacks 05LI "(3)"]
theorem exists_baseChange_lift
    (htrans : TransitionSystem φ) (hcocone : IsCoconeAlg φ ψ)
    (hcolimM : IsModuleColimit φ ψ M)
    (hN : Module.FinitePresentation A N)
    (v : S ⊗[A] N →ₗ[S] S ⊗[A] M) :
    ∃ (i : ι) (vi : (R i) ⊗[A] N →ₗ[R i] (R i) ⊗[A] M),
      (v.restrictScalars A) ∘ₗ (canonMod ψ N i)
        = (canonMod ψ M i) ∘ₗ (vi.restrictScalars A) := by
  obtain ⟨i, g, hg⟩ := exists_canonMod_comp_eq φ ψ htrans hcocone hcolimM
    (v.restrictScalars A ∘ₗ TensorProduct.mk A S N 1)
  refine ⟨i, LinearMap.liftBaseChange (R i) g, TensorProduct.ext' fun r n ↦ ?_⟩
  have hn : canonMod ψ M i (g n) = v (1 ⊗ₜ n) := LinearMap.congr_fun hg n
  simp [canonMod_smul, hn, ← map_smul, TensorProduct.smul_tmul']

/-- If `M` is finite, `N` is finitely presented, and `u : M → N` has base change to `R` an
isomorphism, then its base change to some `R_i` is an isomorphism. -/
@[stacks 05LI "(4)"]
theorem exists_baseChange_bijective
    (htrans : TransitionSystem φ) (hcocone : IsCoconeAlg φ ψ)
    (hcolimM : IsModuleColimit φ ψ M) (hcolimN : IsModuleColimit φ ψ N)
    (hM : Module.Finite A M) (hN : Module.FinitePresentation A N)
    (u : M →ₗ[A] N)
    (h : Function.Bijective (LinearMap.baseChange S u)) :
    ∃ i : ι, Function.Bijective (LinearMap.baseChange (R i) u) := by
  let e : S ⊗[A] M ≃ₗ[S] S ⊗[A] N := LinearEquiv.ofBijective (LinearMap.baseChange S u) h
  have : Module.Finite A N := inferInstance
  obtain ⟨i, g, hg⟩ := exists_canonMod_comp_eq φ ψ htrans hcocone hcolimM
    (e.symm.toLinearMap.restrictScalars A ∘ₗ TensorProduct.mk A S N 1)
  have hg (n : N) : canonMod ψ M i (g n) = e.symm (1 ⊗ₜ n) := LinearMap.congr_fun hg n
  obtain ⟨jM, hjM, hM⟩ := exists_transMod_eq_of_canonMod_eq φ ψ htrans hcolimM i (g ∘ₗ u)
    (TensorProduct.mk A (R i) M 1) fun m ↦ (hg (u m)).trans <|
      e.symm_apply_eq.2 (by simp [e])
  obtain ⟨jN, hjN, hN⟩ := exists_transMod_eq_of_canonMod_eq φ ψ htrans hcolimN i
    ((LinearMap.baseChange (R i) u).restrictScalars A ∘ₗ g) (TensorProduct.mk A (R i) N 1)
    fun n ↦ (canonMod_baseChange ψ u i (g n)).trans <| by
      rw [hg]; exact (e.apply_symm_apply (1 ⊗ₜ n)).trans (by simp)
  obtain ⟨j, hj, hj'⟩ := directed_of (· ≤ ·) jM jN
  let g' := LinearMap.liftBaseChange (R j) (transMod φ M (hjM.trans hj) ∘ₗ g)
  suffices h : LinearMap.baseChange (R j) u ∘ₗ g' = .id ∧ g' ∘ₗ LinearMap.baseChange (R j) u = .id
    from ⟨j, Function.bijective_iff_has_inverse.2
      ⟨g', LinearMap.congr_fun h.2, LinearMap.congr_fun h.1⟩⟩
  constructor
  · refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
    exact LinearMap.ext fun n ↦ by
      simpa [g', ← transMod_baseChange] using hN j hj' n
  · refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
    exact LinearMap.ext fun m ↦ by simpa [g'] using hM j hj m

end Statements

end DCAG.FinitePresentation.ColimitDescent
