/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/MittagLeffler.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Module.Kaplansky

/-!
# Universal injectivity from injectivity modulo the maximal ideal

Let `(R, 𝔪)` be a local ring and let `u : M → N` be linear with `M` projective and `N` flat.

## Main results

* `Module.Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal`: if `M/𝔪M → N/𝔪N` is
  injective, then `u` is universally injective.
* `Module.Flat.rTensor_injective_of_projective_of_mem_maximalIdeal_smul_top`: the same with the
  hypothesis that `u x ∈ 𝔪N` implies `x ∈ 𝔪M`.

## References

* [Stacks Project, Tag 05FQ](https://stacks.math.columbia.edu/tag/05FQ)
-/

@[expose] public section

universe u v w

open IsLocalRing DCAG.UniversalInjectivity.FGIdealTest

/-- Every basis coordinate of an element of `I • ⊤` lies in `I`. -/
private theorem Module.Basis.repr_mem_of_mem_ideal_smul_top {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {ι : Type w} (b : Module.Basis ι R M) (I : Ideal R) {x : M}
    (hx : x ∈ I • (⊤ : Submodule R M)) : ∀ i, b.repr x i ∈ I := by
  refine Submodule.smul_induction_on (p := fun y ↦ ∀ i, b.repr y i ∈ I) hx
    (fun r hr n _ i ↦ ?_) (fun y z hy hz i ↦ ?_)
  · simpa using I.mul_mem_right _ hr
  · simpa using I.add_mem (hy i) (hz i)

/-- In a free module, membership in `I • ⊤` is membership of every basis coordinate in `I`. -/
private theorem Module.Basis.mem_ideal_smul_top_iff {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {ι : Type w} (b : Module.Basis ι R M) (I : Ideal R) (x : M) :
    x ∈ I • (⊤ : Submodule R M) ↔ ∀ i, b.repr x i ∈ I := by
  refine ⟨b.repr_mem_of_mem_ideal_smul_top I, fun hx ↦ ?_⟩
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hx i) Submodule.mem_top

/-- Injectivity of the reduction `M/IM → N/IN` of a linear map is the statement that `f x ∈ I • ⊤`
forces `x ∈ I • ⊤`. This is the form of the hypothesis used throughout. -/
theorem Submodule.injective_mapQ_smul_top_iff {R : Type u} [CommRing R] {M : Type v}
    {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (I : Ideal R) :
    Function.Injective ((I • (⊤ : Submodule R M)).mapQ (I • (⊤ : Submodule R N)) f
        (Submodule.smul_top_le_comap_smul_top I f)) ↔
      ∀ x : M, f x ∈ I • (⊤ : Submodule R N) → x ∈ I • (⊤ : Submodule R M) := by
  exact injective_mapQ_iff f _

/-- Let `f : M → N` be injective modulo the maximal ideal with `M` finite free and `N` flat, and let
`I` be an ideal. If `f x ∈ IN`, then `x ∈ IM`. -/
private theorem mem_ideal_smul_top_of_free_of_finite {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Flat R N] (f : M →ₗ[R] N)
    (hf : ∀ x : M, f x ∈ maximalIdeal R • (⊤ : Submodule R N) →
      x ∈ maximalIdeal R • (⊤ : Submodule R M))
    {I : Ideal R} {x : M} (hx : f x ∈ I • (⊤ : Submodule R N)) :
    x ∈ I • (⊤ : Submodule R M) := by
  -- `f x = ∑ t ∈ T, c t • t` with `c t ∈ I`, a relation in `N` on the free module `M × (T → R)`
  rw [show (⊤ : Submodule R N) = Submodule.span R (Set.range (id : N → N)) by simp,
    Submodule.mem_ideal_smul_span_iff_exists_sum] at hx
  obtain ⟨a, ha, hsum⟩ := hx
  let c (t : a.support) : R := a t
  let φ : M × (a.support → R) →ₗ[R] N :=
    f.coprod (-Fintype.linearCombination R fun t : a.support ↦ (t : N))
  have hφ : φ (x, c) = 0 := by
    simp [φ, c, Fintype.linearCombination_apply, ← hsum, Finsupp.sum,
      Finset.sum_attach a.support fun n ↦ a n • n]
  -- by flatness the relation comes from a finite free module `F`, and `M → F` splits
  obtain ⟨k, α, ψ, hfac, hα⟩ := Module.Flat.exists_factorization_of_apply_eq_zero_of_free hφ
  let β := α ∘ₗ LinearMap.inl R M (a.support → R)
  have hψβ : ψ ∘ₗ β = f := by rw [← LinearMap.comp_assoc, ← hfac, LinearMap.coprod_inl]
  have hβ (m : M) (hm : β m ∈ maximalIdeal R • (⊤ : Submodule R (Fin k →₀ R))) :
      m ∈ maximalIdeal R • (⊤ : Submodule R M) :=
    hf m (hψβ ▸ Submodule.smul_top_le_comap_smul_top _ ψ hm)
  obtain ⟨ρ, hρ⟩ := (split_injective_iff_lTensor_residueField_injective β).mpr <| by
    rw [LinearMap.lTensor_inj_iff_rTensor_inj]
    exact (injective_mapQ_smul_top_iff β _).mp ((Submodule.injective_mapQ_smul_top_iff β _).mpr hβ)
  have hβx : β x ∈ I • (⊤ : Submodule R (Fin k →₀ R)) := by
    have h : β x = -α (LinearMap.inr R M (a.support → R) c) := by
      rw [eq_neg_iff_add_eq_zero, LinearMap.comp_apply, ← map_add, ← hα]
      simp
    rw [h]
    refine Submodule.neg_mem _
      (Submodule.smul_top_le_comap_smul_top I (α ∘ₗ LinearMap.inr R M _) ?_)
    exact ((Pi.basisFun R a.support).mem_ideal_smul_top_iff I c).mpr fun t ↦ by simpa [c] using ha t
  rw [← LinearMap.id_apply (R := R) x, ← hρ]
  exact Submodule.smul_top_le_comap_smul_top I ρ hβx

/-- Let `(R, 𝔪)` be a local ring and let `u : M → N` be linear with `M` projective and `N` flat. If
`u x ∈ 𝔪N` implies `x ∈ 𝔪M`, then `u ⊗ Q` is injective for every module `Q`. -/
@[stacks 05FQ]
theorem Module.Flat.rTensor_injective_of_projective_of_mem_maximalIdeal_smul_top
    {R M N : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Flat R N] (u : M →ₗ[R] N)
    (hu : ∀ x : M, u x ∈ maximalIdeal R • (⊤ : Submodule R N) →
      x ∈ maximalIdeal R • (⊤ : Submodule R M))
    (Q : Type*) [AddCommGroup Q] [Module R Q] : Function.Injective (u.rTensor Q) := by
  have : Module.Free R M := Module.free_of_projective_of_isLocalRing
  refine Module.Flat.rTensor_injective_of_forall_injective_mapQ_smul_top u (fun I _ ↦ ?_) Q
  rw [Submodule.injective_mapQ_smul_top_iff]
  intro x hx
  -- `x` lies in the finite free summand spanned by the basis vectors that occur in it
  let b := (Module.Free.chooseBasis R M).repr
  let T := (b x).support
  let e : (T →₀ R) →ₗ[R] M := b.symm.toLinearMap ∘ₗ Finsupp.lmapDomain R R Subtype.val
  let π : M →ₗ[R] T →₀ R := Finsupp.lcomapDomain Subtype.val Subtype.val_injective ∘ₗ b.toLinearMap
  have hπe (d) : π (e d) = d := by
    simpa [π, e] using Finsupp.comapDomain_mapDomain _ Subtype.val_injective d
  have hex : e (π x) = x := b.injective <| by
    simpa [e, π] using Finsupp.mapDomain_comapDomain _ Subtype.val_injective (b x)
      (by simp [T, Set.subset_def])
  rw [← hex]
  refine Submodule.smul_top_le_comap_smul_top I e (mem_ideal_smul_top_of_free_of_finite (u ∘ₗ e)
    (fun d hd ↦ ?_) (by rwa [LinearMap.comp_apply, hex]))
  simpa [hπe d] using Submodule.smul_top_le_comap_smul_top _ π (hu (e d) hd)

/-- Let `(R, 𝔪)` be a local ring and let `u : M → N` be linear with `M` projective and `N` flat. If
`M/𝔪M → N/𝔪N` is injective, then `u ⊗ Q` is injective for every module `Q`. -/
@[stacks 05FQ]
theorem Module.Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal
    {R M N : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Flat R N] (u : M →ₗ[R] N)
    (hu : Function.Injective ((maximalIdeal R • (⊤ : Submodule R M)).mapQ
      (maximalIdeal R • (⊤ : Submodule R N)) u
      (Submodule.smul_top_le_comap_smul_top (maximalIdeal R) u)))
    (Q : Type*) [AddCommGroup Q] [Module R Q] : Function.Injective (u.rTensor Q) :=
  Module.Flat.rTensor_injective_of_projective_of_mem_maximalIdeal_smul_top u
    ((Submodule.injective_mapQ_smul_top_iff u (maximalIdeal R)).mp hu) Q
