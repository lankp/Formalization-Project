/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriteria/SquareZeroTor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective

/-!
# Vanishing of `Tor₁` against modules killed by an ideal

Let `J` be an ideal of `S` and `N` an `S`-module with `N ⧸ JN` flat over `S ⧸ J`. The vanishing of
`Tor₁(Q, N)` is stated as injectivity of `K ⊗ N → (Q →₀ S) ⊗ N`, with `K` the kernel of the
canonical surjection `(Q →₀ S) → Q`.

## Main results

* `rTensor_ker_injective_of_smul_top_eq_bot`: if `J ⊗ N → N` is injective, then `Tor₁(Q, N) = 0` for
  every `S`-module `Q` killed by `J`.
* `lTensor_injective_of_rTensor_ker_injective`: if `Tor₁(A, P) = 0`, then `A ⊗ -` keeps a short
  exact sequence `0 → M → N → P → 0` exact.
-/

@[expose] public section

open TensorProduct DCAG.UniversalInjectivity.FGIdealTest

variable {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]

/-- A module that `J` kills is a torsion module by `J`. -/
lemma isTorsionBySet_of_smul_top_eq_bot {J : Ideal S} (hN : J • (⊤ : Submodule S N) = ⊥) :
    Module.IsTorsionBySet S N J := fun _ r ↦
  (Submodule.mem_bot S).mp (hN ▸ Submodule.smul_mem_smul r.2 Submodule.mem_top)

/-- If `f : N → P` is injective and `J` kills `P`, then `J` kills `N`. -/
lemma smul_top_eq_bot_of_injective {J : Ideal S} {P : Type*} [AddCommGroup P] [Module S P]
    (f : N →ₗ[S] P) (hf : Function.Injective f) (hP : J • (⊤ : Submodule S P) = ⊥) :
    J • (⊤ : Submodule S N) = ⊥ := by
  refine Submodule.map_injective_of_injective hf
    ((le_bot_iff.mp ?_).trans (Submodule.map_bot _).symm)
  rw [Submodule.map_smul'', ← hP]
  exact Submodule.smul_mono le_rfl le_top

/-- The module `N ⧸ JN` is flat over `S ⧸ J` if and only if `(S ⧸ J) ⊗ N` is. -/
lemma Module.flat_quotient_smul_top_iff_tensorProduct {J : Ideal S} :
    Module.Flat (S ⧸ J) (N ⧸ J • (⊤ : Submodule S N)) ↔ Module.Flat (S ⧸ J) ((S ⧸ J) ⊗[S] N) := by
  have e : (S ⧸ J) ⊗[S] N ≃ₗ[S ⧸ J] N ⧸ J • (⊤ : Submodule S N) :=
    LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (TensorProduct.quotTensorEquivQuotSMul N J)
  exact ⟨fun _ ↦ .of_linearEquiv e, fun _ ↦ .of_linearEquiv e.symm⟩

/-- Let `N ⧸ JN` be flat over `S ⧸ J`. An injective map `f : A → B` of `S`-modules that are
annihilated by `J` stays injective after `N ⊗ -`. See also [SGA, 3 VIB 11.7]. -/
lemma lTensor_injective_of_smul_top_eq_bot (J : Ideal S)
    (hquot : Module.Flat (S ⧸ J) (N ⧸ J • (⊤ : Submodule S N)))
    {A B : Type*} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (hA : J • (⊤ : Submodule S A) = ⊥) (hB : J • (⊤ : Submodule S B) = ⊥)
    (f : A →ₗ[S] B) (hf : Function.Injective f) :
    Function.Injective (f.lTensor N) := by
  have hsurj : Function.Surjective (algebraMap S (S ⧸ J)) := Ideal.Quotient.mk_surjective
  have hA' := isTorsionBySet_of_smul_top_eq_bot hA
  have hB' := isTorsionBySet_of_smul_top_eq_bot hB
  let : Module (S ⧸ J) A := hA'.module
  let : Module (S ⧸ J) B := hB'.module
  have : IsScalarTower S (S ⧸ J) A := hA'.isScalarTower
  have : IsScalarTower S (S ⧸ J) B := hB'.isScalarTower
  have : Module.Flat (S ⧸ J) ((S ⧸ J) ⊗[S] N) :=
    Module.flat_quotient_smul_top_iff_tensorProduct.mp hquot
  -- `f ⊗ N` is the base change of the `S ⧸ J`-linear map `f` along `(S ⧸ J) ⊗ N`
  let f' : A →ₗ[S ⧸ J] B := f.extendScalarsOfSurjective hsurj
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⧸ J) (S ⧸ J) A N
  let e' := TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⧸ J) (S ⧸ J) B N
  have h (t) : f.rTensor N (e t) = e' (f'.rTensor _ t) := by
    induction t with
    | add t t' h h' => simp [h, h']
    | tmul a t =>
      induction t with
      | add t t' h h' => simp only [tmul_add, map_add, h, h']
      | tmul s n => exact congrArg (· ⊗ₜ[S] n) (f'.map_smul s a)
  rw [LinearMap.lTensor_inj_iff_rTensor_inj]
  refine Function.Injective.of_comp_right (g := e) ?_ e.surjective
  rw [show _ ∘ _ = e' ∘ f'.rTensor _ from funext h]
  exact e'.injective.comp (Module.Flat.rTensor_preserves_injective_linearMap f' hf)

/-- The ideal `J` kills `P ⧸ JP`. -/
lemma smul_top_quotient_smul_top (J : Ideal S) (P : Type*) [AddCommGroup P] [Module S P] :
    J • (⊤ : Submodule S (P ⧸ J • (⊤ : Submodule S P))) = ⊥ := by
  rw [← Submodule.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul'', Submodule.mkQ_map_self]

/-- Let `J ⊗ N → N` be injective and let `P` be flat. Then `JP ⊗ N → P ⊗ N` is injective. -/
theorem rTensor_smul_top_subtype_injective (J : Ideal S)
    (htor : Function.Injective (TensorProduct.lift ((LinearMap.lsmul S N).comp J.subtype)))
    (P : Type*) [AddCommGroup P] [Module S P] [Module.Flat S P] :
    Function.Injective (LinearMap.rTensor N (J • (⊤ : Submodule S P)).subtype) := by
  -- `P ⊗ J → JP` is surjective, and `P ⊗ J ⊗ N → P ⊗ N` is injective because `P` is flat
  let τ : P ⊗[S] J →ₗ[S] P := TensorProduct.lift ((LinearMap.lsmul S P).flip.compl₂ J.subtype)
  have hτ (t) : τ t ∈ J • (⊤ : Submodule S P) := by
    induction t with
    | tmul p j => exact Submodule.smul_mem_smul j.2 Submodule.mem_top
    | add t t' h h' => exact map_add τ t t' ▸ add_mem h h'
  let σ := τ.codRestrict _ hτ
  have hσ : Function.Surjective σ := by
    rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ : ∃ t, τ t = x := by
      refine Submodule.smul_induction_on hx (fun r hr p _ ↦ ⟨p ⊗ₜ ⟨r, hr⟩, by simp [τ]⟩) ?_
      rintro _ _ ⟨t, rfl⟩ ⟨t', rfl⟩
      exact ⟨t + t', map_add _ _ _⟩
    exact ⟨t, rfl⟩
  have h : (J • (⊤ : Submodule S P)).subtype.rTensor N ∘ₗ σ.rTensor N =
      (TensorProduct.lift ((LinearMap.lsmul S N).comp J.subtype)).lTensor P ∘ₗ
        (TensorProduct.assoc S P J N).toLinearMap :=
    TensorProduct.ext_threefold fun p j n ↦ by simp [σ, τ, TensorProduct.smul_tmul]
  refine Function.Injective.of_comp_right (g := σ.rTensor N) ?_ (LinearMap.rTensor_surjective N hσ)
  rw [← LinearMap.coe_comp, h, LinearMap.coe_comp]
  exact (Module.Flat.lTensor_preserves_injective_linearMap _ htor).comp (LinearEquiv.injective _)

/-- Let `N ⧸ JN` be flat over `S ⧸ J` and let `J ⊗ N → N` be injective. Then `Tor₁(Q, N) = 0` for
every `S`-module `Q` annihilated by `J`. See also [SGA, 1 IV 5.2], [SGA, 1 IV 5.3],
[SGA, 3 VIB 12.7]. -/
theorem rTensor_ker_injective_of_smul_top_eq_bot (J : Ideal S)
    (hquot : Module.Flat (S ⧸ J) (N ⧸ J • (⊤ : Submodule S N)))
    (htor : Function.Injective (TensorProduct.lift ((LinearMap.lsmul S N).comp J.subtype)))
    {Q : Type*} [AddCommGroup Q] [Module S Q] (hQ : J • (⊤ : Submodule S Q) = ⊥) :
    Function.Injective
      (LinearMap.rTensor N (LinearMap.ker (Finsupp.linearCombination S (id : Q → Q))).subtype) := by
  set K := LinearMap.ker (Finsupp.linearCombination S (id : Q → Q))
  let D : Submodule S (Q →₀ S) := J • ⊤
  have hDK : D ≤ K := Submodule.smul_le.mpr fun s hs x _ ↦ by
    rw [LinearMap.mem_ker, map_smul, ← Submodule.mem_bot S, ← hQ]
    exact Submodule.smul_mem_smul hs Submodule.mem_top
  -- compare `D → K → K ⧸ D` with `D → P → P ⧸ D`, where `P = Q →₀ S` and `D = JP`
  let ι : (K ⧸ D.comap K.subtype) →ₗ[S] (Q →₀ S) ⧸ D := Submodule.mapQ _ D K.subtype le_rfl
  have hι : Function.Injective ι := (injective_mapQ_iff _ _).mpr le_rfl
  have hK := smul_top_eq_bot_of_injective ι hι (smul_top_quotient_smul_top J _)
  let e := Submodule.comapSubtypeEquivOfLe hDK
  have h₁ : K.subtype.rTensor N ∘ₗ (D.comap K.subtype).subtype.rTensor N =
      D.subtype.rTensor N ∘ₗ e.toLinearMap.rTensor N :=
    (LinearMap.rTensor_comp N _ _).symm.trans (LinearMap.rTensor_comp N D.subtype e.toLinearMap)
  have h₂ : ι.rTensor N ∘ₗ (D.comap K.subtype).mkQ.rTensor N =
      D.mkQ.rTensor N ∘ₗ K.subtype.rTensor N :=
    (LinearMap.rTensor_comp N _ _).symm.trans (LinearMap.rTensor_comp N D.mkQ K.subtype)
  exact injective_middle_of_exact h₁ h₂
    (rTensor_exact N (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _))
    (rTensor_smul_top_subtype_injective J htor _) (e.rTensor N).injective
    ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp (lTensor_injective_of_smul_top_eq_bot J hquot hK
      (smul_top_quotient_smul_top J _) ι hι))

/-- Let `0 → M → N → P → 0` be a short exact sequence and let `π : (A →₀ R) → A` be the canonical
surjection. If `(ker π) ⊗ P → (A →₀ R) ⊗ P` is injective, that is `Tor₁(A, P) = 0`, then
`A ⊗ M → A ⊗ N` is injective. See also [SGA, 3 VIB 12.7]. -/
theorem lTensor_injective_of_rTensor_ker_injective {R : Type*} [CommRing R]
    {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (f : N →ₗ[R] P) (hf : Function.Surjective f)
    (g : M →ₗ[R] N) (hg : Function.Injective g) (H : Function.Exact g f)
    (A : Type*) [AddCommGroup A] [Module R A]
    (hTor : Function.Injective
      (LinearMap.rTensor P (LinearMap.ker (Finsupp.linearCombination R (id : A → A))).subtype)) :
    Function.Injective (LinearMap.lTensor A g) := by
  set π := Finsupp.linearCombination R (id : A → A)
  set K := LinearMap.ker π
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective R A
  have hK : Function.Exact K.subtype π := LinearMap.exact_subtype_ker_map π
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective M hπ x
  obtain ⟨z, hz⟩ := (rTensor_exact N hK hπ (g.lTensor _ y)).mp <| by
    rw [LinearMap.rTensor_lTensor_comm_apply, hx]
  obtain ⟨w, rfl⟩ := (lTensor_exact K H hf z).mp <| hTor <| by
    rw [map_zero, LinearMap.rTensor_lTensor_comm_apply, hz, ← LinearMap.lTensor_comp_apply,
      H.linearMap_comp_eq_zero, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hy : K.subtype.rTensor M w = y :=
      Module.Flat.lTensor_preserves_injective_linearMap g hg <| by
    rw [← hz, LinearMap.rTensor_lTensor_comm_apply]
  rw [← hy]
  exact (rTensor_exact M hK hπ).apply_apply_eq_zero w
