/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriterionVariant/TorVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor

/-!
# Vanishing of `Tor₁` and the local criterion for flatness

Let `I` be an ideal of `R` and let `M` be an `R`-module with `I ⊗_R M → M` injective and `M/IM` flat
over `R/I`.

## Main results

* `Ideal.rTensor_subtype_map_injective`: if `I ⊗_R N → N` is
  injective for a module `N` over an `R`-algebra `A`, then so is `IA ⊗_A N → N`.
* `DCAG.Flatness.LocalCriterionVariant.rTensor_ker_injective_of_pow_smul_eq_bot`: `Tor₁^R(Q, M) = 0`
  for every `R`-module `Q` annihilated by a power of `I`.
* `DCAG.Flatness.LocalCriterionVariant.lTensor_subtype_injective_of_quotient_annihilated`:
  `M ⊗_R P → M ⊗_R F` is injective for `P ≤ F` with `F/P` annihilated by a power of `I`.

## Implementation notes

The module `M` is the left factor, so that the tensor products are modules over an algebra `S` that
acts on `M`.

## References

* [StacksProject 00ML](https://stacks.math.columbia.edu/tag/00ML)
* [StacksProject 051C](https://stacks.math.columbia.edu/tag/051C)
* [StacksProject 00M6](https://stacks.math.columbia.edu/tag/00M6)
-/

@[expose] public section

universe u v w x

open TensorProduct DCAG.UniversalInjectivity.FGIdealTest

namespace Ideal

/-- Let `A` be an `R`-algebra and let `N` be an `A`-module. If `I ⊗_R N → N` is injective, then so
is `IA ⊗_A N → N`. -/
theorem rTensor_subtype_map_injective {R : Type*} [CommRing R]
    (A : Type*) [CommRing A] [Algebra R A] (I : Ideal R)
    (N : Type*) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (h : Function.Injective (LinearMap.rTensor N I.subtype)) :
    Function.Injective (LinearMap.rTensor N (I.map (algebraMap R A)).subtype) := by
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj] at h ⊢
  let τ : A ⊗[R] I →ₗ[A] I.map (algebraMap R A) := (Algebra.idealMap A I).liftBaseChange A
  have hτ' (a : A) (i : I) : (τ (a ⊗ₜ i) : A) = a * algebraMap R A i := rfl
  have hτ : Function.Surjective τ := by
    rintro ⟨x, hx⟩
    suffices h : ∃ t, (τ t : A) = x from h.imp fun _ ↦ Subtype.ext
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      exact ⟨1 ⊗ₜ ⟨r, hr⟩, by simp [hτ']⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨t, rfl⟩, t', rfl⟩ := And.intro hx hy
      exact ⟨t + t', by simp⟩
    | smul a x _ hx =>
      obtain ⟨t, rfl⟩ := hx
      exact ⟨a • t, by simp⟩
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R A A N I
  have hcomp (t) : TensorProduct.rid A N ((I.map (algebraMap R A)).subtype.lTensor N
      (τ.lTensor N t)) = TensorProduct.rid R N (I.subtype.lTensor N (e t)) := by
    induction t with
    | add t t' h h' => simp only [map_add, h, h']
    | tmul n t =>
      induction t with
      | add t t' h h' => simp only [tmul_add, map_add, h, h']
      | tmul a i => simp [hτ', e, mul_smul, smul_comm a (i : R)]
  refine .of_comp_right (g := τ.lTensor N) (.of_comp (f := TensorProduct.rid A N) ?_)
    (LinearMap.lTensor_surjective N hτ)
  rw [show _ ∘ _ ∘ _ = TensorProduct.rid R N ∘ I.subtype.lTensor N ∘ e from funext hcomp]
  exact (TensorProduct.rid R N).injective.comp (h.comp e.injective)

end Ideal

namespace DCAG.Flatness.LocalCriterionVariant

variable {R : Type u} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]

/-- The injectivity of `I ⊗_R M → R ⊗_R M` in the equivalent form `I ⊗_R M → M`. -/
private theorem lift_lsmul_injective_of_rTensor_injective (I : Ideal R)
    (htor : Function.Injective (LinearMap.rTensor M I.subtype)) :
    Function.Injective (TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype)) := by
  have heq :
    (TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M I.subtype) =
      TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype) := by
    apply TensorProduct.ext'; intro j n; simp
  rw [← heq, LinearMap.coe_comp]
  exact (TensorProduct.lid R M).injective.comp htor

/-- `Tor₁^R(M, Q) = 0` for an `R`-module `Q` annihilated by `I`, in the concrete form that the
canonical free presentation of `M` stays left exact after tensoring with `Q`. -/
private theorem rTensor_ker_injective_of_smul_eq_bot (I : Ideal R)
    (hquot : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (htor : Function.Injective (TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype)))
    {Q : Type x} [AddCommGroup Q] [Module R Q] (hQ : I • (⊤ : Submodule R Q) = ⊥) :
    Function.Injective
      (LinearMap.rTensor Q
        (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype) := by
  have hfirst :
    Function.Injective
      (LinearMap.rTensor M (LinearMap.ker (Finsupp.linearCombination R (id : Q → Q))).subtype) :=
    rTensor_ker_injective_of_smul_top_eq_bot I hquot htor hQ
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  exact
    lTensor_injective_of_rTensor_ker_injective (Finsupp.linearCombination R (id : M → M))
      (Finsupp.linearCombination_id_surjective R M) _ (Submodule.subtype_injective _)
      (LinearMap.exact_subtype_ker_map (Finsupp.linearCombination R (id : M → M))) Q hfirst

/-- Two out of three for the vanishing of `Tor₁^R(M, -)`: if it vanishes on a submodule `P` of
`Q` and on `Q/P`, it vanishes on `Q`. -/
private theorem rTensor_ker_injective_of_submodule {Q : Type x} [AddCommGroup Q] [Module R Q]
    (P : Submodule R Q)
    (hP :
      Function.Injective
        (LinearMap.rTensor ↥P (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype))
    (hQP :
      Function.Injective
        (LinearMap.rTensor (Q ⧸ P)
          (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype)) :
    Function.Injective
      (LinearMap.rTensor Q
        (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype) := by
  set K := LinearMap.ker (Finsupp.linearCombination R (id : M → M))
  exact injective_middle_of_exact (LinearMap.rTensor_comp_lTensor_comm K.subtype P.subtype)
    (LinearMap.rTensor_comp_lTensor_comm K.subtype P.mkQ)
    (lTensor_exact K (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective)
    (Module.Flat.lTensor_preserves_injective_linearMap P.subtype P.subtype_injective) hP hQP

/-- `Tor₁^R(M, Q) = 0` for every `R`-module `Q` annihilated by a power of `I`. -/
private theorem rTensor_ker_injective_of_pow_smul_eq_bot (I : Ideal R)
    (hquot : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (htor : Function.Injective (TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype)))
    (Q : Type x) [AddCommGroup Q] [Module R Q] (m : ℕ) (hQ : (I ^ m) • (⊤ : Submodule R Q) = ⊥) :
    Function.Injective
      (LinearMap.rTensor Q
        (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype) := by
  induction m generalizing Q with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hQ
    have : Subsingleton Q :=
      (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top hQ.symm)
    exact Function.injective_of_subsingleton _
  | succ k ih =>
    set P : Submodule R Q := I • (⊤ : Submodule R Q) with hPdef
    have hkP : I ^ k • P = ⊥ := by
      rw [hPdef, smul_smul, ← pow_succ]
      exact hQ
    have hPtop : (I ^ k) • (⊤ : Submodule R ↥P) = ⊥ := by
      have hmap : Submodule.map P.subtype ((I ^ k) • (⊤ : Submodule R ↥P)) = I ^ k • P := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      have hinj : Function.Injective (Submodule.map P.subtype) :=
        Submodule.map_injective_of_injective Subtype.coe_injective
      apply hinj
      rw [Submodule.map_bot, hmap, hkP]
    exact rTensor_ker_injective_of_submodule P (ih ↥P hPtop)
      (rTensor_ker_injective_of_smul_eq_bot I hquot htor (smul_top_quotient_smul_top I Q))

/-- If the quotient `Fr/P` is annihilated by a power of `I`, then `M ⊗_R P → M ⊗_R Fr` is
injective. -/
private theorem lTensor_subtype_injective_of_quotient_annihilated (I : Ideal R)
    (hquot : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (htor : Function.Injective (TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype)))
    {Fr : Type x} [AddCommGroup Fr] [Module R Fr] (P : Submodule R Fr) (m : ℕ)
    (h : (I ^ m) • (⊤ : Submodule R (Fr ⧸ P)) = ⊥) :
    Function.Injective (LinearMap.lTensor M P.subtype) :=
  lTensor_injective_of_rTensor_ker_injective P.mkQ P.mkQ_surjective P.subtype P.subtype_injective
    (LinearMap.exact_subtype_mkQ P) M (rTensor_ker_injective_of_pow_smul_eq_bot I hquot htor
      (Fr ⧸ P) m h)

/-- An ideal annihilates the quotient of the ring by it. -/
private theorem smul_top_quotient_self (A : Ideal R) : A • (⊤ : Submodule R (R ⧸ A)) = ⊥ := by
  calc
    A • (⊤ : Submodule R (R ⧸ A)) = A • Submodule.map A.mkQ (⊤ : Submodule R R) := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    _ = Submodule.map A.mkQ (A • (⊤ : Submodule R R)) := by rw [Submodule.map_smul'']
    _ = Submodule.map A.mkQ A := by simp
    _ = ⊥ := A.mkQ_map_self

/-- What annihilates a module annihilates each of its quotients. -/
private theorem smul_top_quotient_of_smul_top {A : Ideal R} {X : Type x} [AddCommGroup X]
    [Module R X] (hX : A • (⊤ : Submodule R X) = ⊥) (P : Submodule R X) :
    A • (⊤ : Submodule R (X ⧸ P)) = ⊥ := by
  calc
    A • (⊤ : Submodule R (X ⧸ P)) = A • Submodule.map P.mkQ (⊤ : Submodule R X) := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    _ = Submodule.map P.mkQ (A • (⊤ : Submodule R X)) := by rw [Submodule.map_smul'']
    _ = ⊥ := by rw [hX, Submodule.map_bot]

/-- The image of `M ⊗_R N → M ⊗_R J` lies in `K · (M ⊗_R J)` for a submodule `N` of `J` whose
elements lie in `KJ`: such an element is a sum of products `r • b` with `r ∈ K` and `b ∈ J`,
and `m ⊗ (r • b) = r • (m ⊗ b)`. -/
private theorem lTensor_range_subtype_le_smul_top {J : Ideal R} (K : Ideal R) (N : Submodule R ↥J)
    (hN : N ≤ Submodule.comap J.subtype (K • (J : Submodule R R))) :
    LinearMap.range (LinearMap.lTensor M N.subtype) ≤ K • (⊤ : Submodule R (M ⊗[R] ↥J)) := by
  have hP : Submodule.map J.subtype (K • (⊤ : Submodule R ↥J)) = K • (J : Submodule R R) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  have hsub : Submodule.comap J.subtype (K • (J : Submodule R R)) ≤ K • (⊤ : Submodule R ↥J) := by
    rw [← hP, Submodule.comap_map_eq_of_injective Subtype.val_injective]
  have key :
    ∀ (m : M) (y : ↥J),
      y ∈ K • (⊤ : Submodule R ↥J) → m ⊗ₜ[R] y ∈ K • (⊤ : Submodule R (M ⊗[R] ↥J)) := by
    intro m y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr z _
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hz
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul m y => simpa using key m _ (hsub (hN y.2))
  | add u v hu hv =>
    rw [map_add]; exact Submodule.add_mem _ hu hv

end DCAG.Flatness.LocalCriterionVariant
