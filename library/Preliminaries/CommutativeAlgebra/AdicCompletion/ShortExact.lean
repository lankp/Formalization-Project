/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/ShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Ideal
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.CommutativeAlgebra.Flat.FibreCriterionNilpotent
public import Preliminaries.CommutativeAlgebra.Module.Projective.NilpotentIdeal
public import Preliminaries.CommutativeAlgebra.Module.ReduceModIdealExact
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.RingTheory.Smooth.Quotient

/-!
# Adic completion of short exact sequences

## Main results

* `AdicCompletion.map_splitExact_of_projective_quotient_smul_top`: if `M` is flat over `R` and
  `M ⧸ IM` is projective over `R ⧸ I`, the completion of `0 → K → P → M → 0` is split exact.

## References

* [Stacks Project, Tag 05D3](https://stacks.math.columbia.edu/tag/05D3)
-/

@[expose] public section

universe u v w t

namespace DCAG.AdicCompletion.SplitShortExact

section Tower

variable {A : Type*} [CommRing A] (J : Ideal A) {N : Type*} [AddCommGroup N] [Module A N]

/-- The class of `r` in `A ⧸ J` acts on `N/JN` the way `r` does. -/
private lemma mk_smul_eq_smul (r : A) (y : N ⧸ (J • ⊤ : Submodule A N)) :
    Ideal.Quotient.mk J r • y = r • y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

end Tower

section Transfer

/-- Projectivity transfers along a ring isomorphism together with a compatible additive
isomorphism of modules. -/
theorem projective_of_ringEquiv {A B : Type*} [Semiring A] [Semiring B] (σ : A ≃+* B)
    {N : Type*} [AddCommMonoid N] [Module A N] {N' : Type*} [AddCommMonoid N'] [Module B N']
    (φ : N ≃+ N') (hφ : ∀ (a : A) (x : N), φ (a • x) = σ a • φ x)
    (h : Module.Projective A N) : Module.Projective B N' := by
  have := h
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  exact Module.Projective.of_equiv (σ := (σ : A →+* B)) (σ' := (σ.symm : B →+* A))
    { toFun := φ, invFun := φ.symm, map_add' := φ.map_add, map_smul' := hφ,
      left_inv := φ.left_inv, right_inv := φ.right_inv }

end Transfer

section Reductions

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Reduction modulo an ideal preserves surjectivity. -/
private lemma reduceModIdeal_surjective {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (J : Ideal R) {φ : A →ₗ[R] B}
    (hφ : Function.Surjective φ) : Function.Surjective (LinearMap.reduceModIdeal J φ) := by
  intro y
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨a, rfl⟩ := hφ b
  exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- Reduction modulo an ideal is functorial. -/
private lemma reduceModIdeal_comp {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (J : Ideal R) (φ : A →ₗ[R] B) (ψ : B →ₗ[R] C)
    (x : A ⧸ (J • ⊤ : Submodule R A)) :
    LinearMap.reduceModIdeal J ψ (LinearMap.reduceModIdeal J φ x) =
      LinearMap.reduceModIdeal J (ψ ∘ₗ φ) x := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The transition maps of the tower of reductions commute with reduction of a linear map. -/
private lemma transitionMap_reduceModIdeal {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (φ : A →ₗ[R] B) {m n : ℕ} (hmn : m ≤ n)
    (x : A ⧸ (I ^ n • ⊤ : Submodule R A)) :
    AdicCompletion.transitionMap I B hmn (LinearMap.reduceModIdeal (I ^ n) φ x) =
      LinearMap.reduceModIdeal (I ^ m) φ (AdicCompletion.transitionMap I A hmn x) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The transition maps of the tower of reductions compose. -/
private lemma transitionMap_trans {A : Type*} [AddCommGroup A] [Module R A] {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (x : A ⧸ (I ^ c • ⊤ : Submodule R A)) :
    AdicCompletion.transitionMap I A hab (AdicCompletion.transitionMap I A hbc x) =
      AdicCompletion.transitionMap I A (hab.trans hbc) x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The transition map from a level to itself is the identity. -/
private lemma transitionMap_self {A : Type*} [AddCommGroup A] [Module R A] {a : ℕ} (h : a ≤ a)
    (x : A ⧸ (I ^ a • ⊤ : Submodule R A)) : AdicCompletion.transitionMap I A h x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The zeroth reduction is trivial. -/
private lemma subsingleton_quotient_pow_zero {A : Type*} [AddCommGroup A] [Module R A] :
    Subsingleton (A ⧸ (I ^ 0 • ⊤ : Submodule R A)) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
  exact Submodule.mem_top

/-- The class of `r` in `R ⧸ (J • ⊤)` acts on `B/JB` the way `r` does. This is the action along
which the module structure of `AdicCompletion I B` over `AdicCompletion I R` is defined. -/
private lemma mk_ideal_smul (J : Ideal R) {B : Type*} [AddCommGroup B] [Module R B] (r : R)
    (z : B ⧸ (J • ⊤ : Submodule R B)) :
    Ideal.Quotient.mk (J • ⊤ : Ideal R) r • z = r • z := by
  exact mk_smul_eq_smul J r z

/-- Every `R`-linear map between reductions modulo `J` is semilinear for the action of
`R ⧸ (J • ⊤)`. -/
private lemma smul_reduce (J : Ideal R) {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (φ : (A ⧸ (J • ⊤ : Submodule R A)) →ₗ[R] B ⧸ (J • ⊤ : Submodule R B))
    (a : R ⧸ (J • ⊤ : Ideal R)) (y : A ⧸ (J • ⊤ : Submodule R A)) :
    φ (a • y) = a • φ y := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mk_ideal_smul, map_smul, mk_ideal_smul]

end Reductions

section Main

variable {R : Type u} [CommRing R] (I : Ideal R) {K : Type v} {P : Type w} {M : Type t}
variable [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
variable {f : K →ₗ[R] P} {g : P →ₗ[R] M}

/-- Each reduction `M/IⁿM` is projective over `R ⧸ Iⁿ`. This is Stacks 05CG applied to the ring
`R ⧸ Iⁿ` and the nilpotent ideal generated there by `I`. -/
private lemma projective_quotient_pow [Module.Flat R M]
    (hM : Module.Projective (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))) (n : ℕ) :
    Module.Projective (R ⧸ I ^ n) (M ⧸ (I ^ n • ⊤ : Submodule R M)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := subsingleton_quotient_pow_zero (R := R) (A := M) I
    have := Module.Free.of_subsingleton (R ⧸ I ^ 0) (M ⧸ (I ^ 0 • ⊤ : Submodule R M))
    infer_instance
  have hIn : I ^ n ≤ I := Ideal.pow_le_self hn.ne'
  set J : Ideal (R ⧸ I ^ n) := I.map (Ideal.Quotient.mk (I ^ n)) with hJ
  have := Module.Flat.quotient_smul_top (P := M) (I ^ n)
  refine Module.Flat.projective_of_isNilpotent_of_projective_quotient_smul_top (I := J)
    ⟨n, by rw [hJ, ← Ideal.map_pow]; simp⟩ ?_
  -- `(M ⧸ IⁿM) ⧸ J (M ⧸ IⁿM)` is `M ⧸ IM`.
  have h : ((I • ⊤ : Submodule R M).map (I ^ n • ⊤ : Submodule R M).mkQ) =
      (J • ⊤ : Submodule (R ⧸ I ^ n) (M ⧸ (I ^ n • ⊤ : Submodule R M))).restrictScalars R := by
    have h := Ideal.smul_restrictScalars I
      (⊤ : Submodule (R ⧸ I ^ n) (M ⧸ (I ^ n • ⊤ : Submodule R M)))
    rw [Ideal.Quotient.algebraMap_eq] at h
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ, h,
      Submodule.restrictScalars_top]
  let φ := (Submodule.quotientQuotientEquivQuotient _ _ (Submodule.smul_mono_left hIn)).symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (Submodule.Quotient.restrictScalarsEquiv R _))
  refine projective_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIn).symm φ.toAddEquiv ?_ hM
  intro a x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact φ.map_smul r x

/-- Flatness of `M` in the form `IⁿP ∩ K = IⁿK`: if `f z` lies in `J • P` then `z` lies in
`J • K`, for every ideal `J`. -/
private lemma mem_smul_top_of_apply_mem [Module.Flat R M] (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (J : Ideal R) {z : K}
    (hz : f z ∈ (J • ⊤ : Submodule R P)) : z ∈ (J • ⊤ : Submodule R K) := by
  have hmem : f z ∈ LinearMap.ker g ⊓ (J • ⊤ : Submodule R P) :=
    ⟨by simpa using hfg.apply_apply_eq_zero z, hz⟩
  rw [LinearMap.ker_inf_smul_top_eq_smul_of_flat J g hg, hfg.linearMap_ker_eq,
    LinearMap.range_eq_map, ← Submodule.map_smul''] at hmem
  exact (Submodule.comap_map_eq_of_injective hf _).le hmem

/-- The reduction of `f` modulo `Iⁿ` is injective. -/
private lemma reduceModIdeal_injective [Module.Flat R M] (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (n : ℕ) :
    Function.Injective (LinearMap.reduceModIdeal (I ^ n) f) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [LinearMap.reduceModIdeal_apply, LinearMap.reduceModIdeal_apply,
    Submodule.Quotient.eq] at hab
  rw [Submodule.Quotient.eq]
  exact mem_smul_top_of_apply_mem hf hfg hg (I ^ n) (by rwa [map_sub])

/-- For a splitting `s` of `P/IⁿP → M/IⁿM`, the preimage of its range in `P` maps onto `M`. -/
private lemma surjective_comp_subtype_comap_range (hg : Function.Surjective g) (n : ℕ)
    (s : (M ⧸ (I ^ n • ⊤ : Submodule R M)) →ₗ[R] P ⧸ (I ^ n • ⊤ : Submodule R P))
    (hs : ∀ x, LinearMap.reduceModIdeal (I ^ n) g (s x) = x) :
    Function.Surjective
      (g ∘ₗ ((LinearMap.range s).comap (I ^ n • ⊤ : Submodule R P).mkQ).subtype) := by
  intro y
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (s (Submodule.Quotient.mk y))
  have h : g p - y ∈ (I ^ n • ⊤ : Submodule R P).map g := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hg,
      ← Submodule.Quotient.eq, ← LinearMap.reduceModIdeal_apply (I := I ^ n) g p, hp, hs]
  obtain ⟨q, hq, hgq⟩ := h
  refine ⟨⟨p - q, Submodule.Quotient.mk y, ?_⟩, by simp [hgq]⟩
  rw [map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply, hp,
    (Submodule.Quotient.mk_eq_zero _).2 hq, sub_zero]

/-- A splitting of `P/IⁿP → M/IⁿM` lifts to a splitting of `P/Iⁿ⁺¹P → M/Iⁿ⁺¹M` reducing to it. -/
private lemma exists_splitting_succ (hg : Function.Surjective g)
    (hproj : ∀ n : ℕ, Module.Projective (R ⧸ I ^ n) (M ⧸ (I ^ n • ⊤ : Submodule R M)))
    (n : ℕ) (s : (M ⧸ (I ^ n • ⊤ : Submodule R M)) →ₗ[R] P ⧸ (I ^ n • ⊤ : Submodule R P))
    (hs : ∀ x, LinearMap.reduceModIdeal (I ^ n) g (s x) = x) :
    ∃ t : (M ⧸ (I ^ (n + 1) • ⊤ : Submodule R M)) →ₗ[R] P ⧸ (I ^ (n + 1) • ⊤ : Submodule R P),
      (∀ x, LinearMap.reduceModIdeal (I ^ (n + 1)) g (t x) = x) ∧
      ∀ x, AdicCompletion.transitionMap I P (Nat.le_succ n) (t x) =
        s (AdicCompletion.transitionMap I M (Nat.le_succ n) x) := by
  let P₁ := (LinearMap.range s).comap (I ^ n • ⊤ : Submodule R P).mkQ
  have := hproj (n + 1)
  obtain ⟨u, hu⟩ := Module.projective_lifting_property
    (LinearMap.reduceModIdeal (I ^ (n + 1)) (g ∘ₗ P₁.subtype)) LinearMap.id
    (reduceModIdeal_surjective _ (surjective_comp_subtype_comap_range I hg n s hs))
  let ι := LinearMap.reduceModIdeal (I ^ (n + 1)) P₁.subtype
  have hrange (z) : AdicCompletion.transitionMap I P (Nat.le_succ n) (ι z) ∈
      LinearMap.range s := by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact p.2
  have hι (x) : LinearMap.reduceModIdeal (I ^ (n + 1)) g (ι (u x)) = x :=
    (reduceModIdeal_comp _ _ _ _).trans (LinearMap.congr_fun hu x)
  refine ⟨LinearMap.restrictScalars R (ι ∘ₗ u), hι, fun x ↦ ?_⟩
  obtain ⟨m, hm⟩ := hrange (u x)
  rw [LinearMap.restrictScalars_apply, LinearMap.comp_apply, ← hm, ← hs m, hm,
    ← transitionMap_reduceModIdeal, hι]

/-- The compatible system of splittings `sₙ : M/IⁿM → P/IⁿP`. -/
private lemma exists_compatible_splittings (hg : Function.Surjective g)
    (hproj : ∀ n : ℕ, Module.Projective (R ⧸ I ^ n) (M ⧸ (I ^ n • ⊤ : Submodule R M))) :
    ∃ s : (n : ℕ) → (M ⧸ (I ^ n • ⊤ : Submodule R M)) →ₗ[R] P ⧸ (I ^ n • ⊤ : Submodule R P),
      (∀ n x, LinearMap.reduceModIdeal (I ^ n) g (s n x) = x) ∧
      ∀ (m n : ℕ) (hmn : m ≤ n) x, AdicCompletion.transitionMap I P hmn (s n x) =
        s m (AdicCompletion.transitionMap I M hmn x) := by
  classical
  have h0 : ∀ x, LinearMap.reduceModIdeal (I ^ 0) g
      ((0 : (M ⧸ (I ^ 0 • ⊤ : Submodule R M)) →ₗ[R] P ⧸ (I ^ 0 • ⊤ : Submodule R P)) x) = x := by
    have := subsingleton_quotient_pow_zero (R := R) (A := M) I
    exact fun x ↦ Subsingleton.elim _ _
  have hstep : ∀ (n : ℕ) (s : {s : (M ⧸ (I ^ n • ⊤ : Submodule R M)) →ₗ[R]
        P ⧸ (I ^ n • ⊤ : Submodule R P) //
        ∀ x, LinearMap.reduceModIdeal (I ^ n) g (s x) = x}),
      ∃ t : {t : (M ⧸ (I ^ (n + 1) • ⊤ : Submodule R M)) →ₗ[R]
          P ⧸ (I ^ (n + 1) • ⊤ : Submodule R P) //
          ∀ x, LinearMap.reduceModIdeal (I ^ (n + 1)) g (t x) = x},
        ∀ x, AdicCompletion.transitionMap I P (Nat.le_succ n) (t.1 x) =
          s.1 (AdicCompletion.transitionMap I M (Nat.le_succ n) x) := by
    intro n s
    obtain ⟨t, ht1, ht2⟩ := exists_splitting_succ I hg hproj n s.1 s.2
    exact ⟨⟨t, ht1⟩, ht2⟩
  choose F hF using hstep
  set σ : (n : ℕ) → {s : (M ⧸ (I ^ n • ⊤ : Submodule R M)) →ₗ[R]
      P ⧸ (I ^ n • ⊤ : Submodule R P) // ∀ x, LinearMap.reduceModIdeal (I ^ n) g (s x) = x} :=
    fun n ↦ Nat.rec ⟨0, h0⟩ (fun k ih ↦ F k ih) n with hσ
  have hσsucc : ∀ n x, AdicCompletion.transitionMap I P (Nat.le_succ n) ((σ (n + 1)).1 x) =
      (σ n).1 (AdicCompletion.transitionMap I M (Nat.le_succ n) x) := fun n ↦ hF n (σ n)
  refine ⟨fun n ↦ (σ n).1, fun n ↦ (σ n).2, ?_⟩
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => intro x; rw [transitionMap_self, transitionMap_self]
  | succ n hmn ih =>
      intro x
      rw [← transitionMap_trans I hmn (Nat.le_succ n), hσsucc, ih,
        transitionMap_trans]

end Main

/-- Completion preserves a short exact sequence whose quotient is flat. -/
theorem map_shortExact_of_flat {R : Type u} [CommRing R]
    (I : Ideal R) {K : Type v} {P : Type w} {M : Type t} [AddCommGroup K] [Module R K]
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [Module.Flat R M]
    {f : K →ₗ[R] P} {g : P →ₗ[R] M} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (AdicCompletion.map I f) ∧
      Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I g) ∧
      Function.Surjective (AdicCompletion.map I g) := by
  classical
  have hinj : ∀ n : ℕ, Function.Injective (LinearMap.reduceModIdeal (I ^ n) f) :=
    reduceModIdeal_injective I hf hfg hg
  refine ⟨?_, ?_, AdicCompletion.map_surjective I hg⟩
  · intro x y hxy
    refine AdicCompletion.ext fun n ↦ hinj n ?_
    simpa only [AdicCompletion.map_val_apply] using congrArg (fun z ↦ z.val n) hxy
  · refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
    · have hyn : ∀ n, LinearMap.reduceModIdeal (I ^ n) g (y.val n) = 0 := fun n ↦ by
        simpa only [AdicCompletion.map_val_apply, AdicCompletion.val_zero_apply] using
          congrArg (fun z ↦ z.val n) hy
      choose c hc using fun n ↦
        (LinearMap.reduceModIdeal_exact (I ^ n) f g hfg hg (y.val n)).1 (hyn n)
      have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
          AdicCompletion.transitionMap I K hmn (c n) = c m := by
        intro m n hmn
        refine hinj m ?_
        rw [← transitionMap_reduceModIdeal, hc, hc]
        exact y.2 hmn
      refine ⟨(⟨c, hcompat⟩ : AdicCompletion I K), AdicCompletion.ext fun n ↦ ?_⟩
      exact (AdicCompletion.map_val_apply I f _).trans (hc n)
    · rintro ⟨x, rfl⟩
      refine AdicCompletion.ext fun n ↦ ?_
      rw [AdicCompletion.map_val_apply, AdicCompletion.map_val_apply, reduceModIdeal_comp,
        hfg.linearMap_comp_eq_zero]
      simp

/-- Let `0 → K → P → M → 0` be a short exact sequence of `R`-modules. If `M` is flat over `R` and
`M/IM` is projective over `R/I`, then the sequence of `I`-adic completions is split exact. -/
@[stacks 05D3, ega "0 7.3.1" "special case"]
theorem _root_.AdicCompletion.map_splitExact_of_projective_quotient_smul_top {R : Type u}
    [CommRing R]
    (I : Ideal R) {K : Type v} {P : Type w} {M : Type t} [AddCommGroup K] [Module R K]
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [Module.Flat R M]
    {f : K →ₗ[R] P} {g : P →ₗ[R] M} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g)
    (hM : Module.Projective (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))) :
    Function.Injective (AdicCompletion.map I f) ∧
      Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I g) ∧
      ∃ s : AdicCompletion I M →ₗ[AdicCompletion I R] AdicCompletion I P,
        AdicCompletion.map I g ∘ₗ s = LinearMap.id := by
  obtain ⟨hinj, hex, -⟩ := map_shortExact_of_flat I hf hfg hg
  refine ⟨hinj, hex, ?_⟩
  obtain ⟨s, hs1, hs2⟩ := exists_compatible_splittings I hg
    (projective_quotient_pow I hM)
  refine ⟨{ toFun := fun x ↦ ⟨fun n ↦ s n (x.val n), fun {m n} hmn ↦ ?_⟩
            map_add' := fun x y ↦ ?_
            map_smul' := fun r x ↦ ?_ }, ?_⟩
  · rw [hs2 m n hmn]
    exact congrArg _ (x.2 hmn)
  · exact AdicCompletion.ext fun n ↦ by
      simp only [AdicCompletion.val_add_apply]
      exact map_add _ _ _
  · refine AdicCompletion.ext fun n ↦ ?_
    simp only [AdicCompletion.smul_eval, RingHom.id_apply]
    exact smul_reduce (I ^ n) (s n) (r.val n) (x.val n)
  · refine LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_
    rw [LinearMap.comp_apply, AdicCompletion.map_val_apply, LinearMap.id_apply]
    exact hs1 n (x.val n)

end DCAG.AdicCompletion.SplitShortExact

namespace AdicCompletion

add_to_stacks 0315 "(1)" AdicCompletion.map_surjective_of_mkQ_comp_surjective
add_to_ega "0 7.3.1" "more general" AdicCompletion.map_surjective_of_mkQ_comp_surjective
add_to_stacks 0315 "(2)" AdicCompletion.map_surjective
add_to_stacks 0315 "(4)" AdicCompletion.ofTensorProduct_surjective_of_finite
add_to_ega "0 7.2.12" "special case" AdicCompletion.ofTensorProduct_surjective_of_finite
add_to_ega "0 7.3.3" "partial" AdicCompletion.ofTensorProduct_surjective_of_finite

end AdicCompletion
