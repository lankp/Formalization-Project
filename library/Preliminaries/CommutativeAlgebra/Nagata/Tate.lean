/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Tate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.Finiteness
public import Preliminaries.CommutativeAlgebra.Nagata.JapaneseCriteria
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Tate's theorem on N-2 domains

## Main results

* `IsJapaneseRing.of_quotient_span_singleton`: let `R` be a Noetherian integrally closed domain,
  complete along `xR`, with `R ⧸ xR` an N-2 domain. Then `R` is N-2.

## References

* [Grothendieck and Dieudonné, *Éléments de géométrie algébrique*][EGA], Theorem 23.1.3
* [Stacks Project, Tag 032P](https://stacks.math.columbia.edu/tag/032P)
-/

@[expose] public section

universe u

variable {R : Type u} [CommRing R] [IsDomain R]
  {M : Type u} [Field M] [Algebra R M] [Algebra (FractionRing R) M]
  [IsScalarTower R (FractionRing R) M]

private theorem algebraMap_inj : Function.Injective (algebraMap R M) := by
  rw [IsScalarTower.algebraMap_eq R (FractionRing R) M]
  exact (FaithfulSMul.algebraMap_injective (FractionRing R) M).comp
    (IsFractionRing.injective R (FractionRing R))

/-- In a Noetherian domain, an element divisible by every power of a prime generator `x` is zero. -/
private theorem eq_zero_of_forall_pow_dvd [IsNoetherianRing R] {x : R}
    (hp : (Ideal.span {x}).IsPrime) {r : R} (h : ∀ n : ℕ, x ^ n ∣ r) : r = 0 :=
  (IsHausdorff.of_isDomain _ hp.ne_top).haus r fun n ↦ SModEq.zero.mpr (by
    simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h n)

/-- Cancel the largest possible power of `x` from a nonzero family: if some `a j ≠ 0`, then
`a i = x ^ N * c i` for all `i`, for some `N` and some family `c` not contained in `x R`. -/
private theorem exists_pow_mul_not_mem [IsNoetherianRing R] {x : R}
    (hp : (Ideal.span {x}).IsPrime) {ι : Type*} (a : ι → R) {j : ι} (hj : a j ≠ 0) :
    ∃ (N : ℕ) (c : ι → R), (∀ i, a i = x ^ N * c i) ∧ ∃ i, c i ∉ Ideal.span {x} := by
  classical
  have hex : ∃ n, ¬ ∀ i, x ^ n ∣ a i := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hj (eq_zero_of_forall_pow_dvd hp fun n ↦ hall n j)
  have hspec : ¬ ∀ i, x ^ Nat.find hex ∣ a i := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hspec
    simp at hspec
  obtain ⟨N, hN⟩ : ∃ N, Nat.find hex = N + 1 := ⟨Nat.find hex - 1, by lia⟩
  have hdvd : ∀ i, x ^ N ∣ a i := not_not.mp (Nat.find_min hex (by lia))
  choose c hc using hdvd
  refine ⟨N, c, hc, ?_⟩
  by_contra hall
  simp only [not_exists, not_not] at hall
  refine hspec fun i ↦ ?_
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hall i)
  rw [hN, hc i, ← hd]
  exact ⟨d, by ring⟩

variable [IsIntegrallyClosed R]

private theorem exists_pow_eq {q : ℕ}
    (hMq : ∀ a : M, ∃ k : FractionRing R, a ^ q = algebraMap (FractionRing R) M k)
    (s : integralClosure R M) : ∃ r : R, (s : M) ^ q = algebraMap R M r := by
  obtain ⟨k, hk⟩ := hMq (s : M)
  have hint : IsIntegral R ((s : M) ^ q) := s.2.pow q
  rw [hk] at hint
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (FaithfulSMul.algebraMap_injective _ _) hint)
  exact ⟨r, by rw [hk, ← hr, ← IsScalarTower.algebraMap_apply]⟩

private theorem mem_span_singleton_iff_exists_pow_eq {q : ℕ} (hq : 0 < q)
    (hMq : ∀ a : M, ∃ k : FractionRing R, a ^ q = algebraMap (FractionRing R) M k) {x : R}
    {y : integralClosure R M} (hy : (y : M) ^ q = algebraMap R M x) (s : integralClosure R M)
    (hx : x ≠ 0) : s ∈ Ideal.span {y} ↔ ∃ r : R, (s : M) ^ q = algebraMap R M (x * r) := by
  have hx0 : algebraMap R M x ≠ 0 := fun h ↦ hx ((map_eq_zero_iff _ algebraMap_inj).mp h)
  have hy0 : (y : M) ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne'] at hy
    exact hx0 hy.symm
  constructor
  · rintro hs
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    obtain ⟨r, hr⟩ := exists_pow_eq hMq t
    refine ⟨r, ?_⟩
    rw [Subalgebra.coe_mul, mul_pow, hr, hy, map_mul]
    ring
  · rintro ⟨r, hr⟩
    have hupow : ((s : M) / (y : M)) ^ q = algebraMap R M r := by
      rw [div_pow, hr, hy, map_mul, mul_comm, mul_div_assoc, div_self hx0, mul_one]
    have huint : IsIntegral R ((s : M) / (y : M)) :=
      IsIntegral.of_pow hq (by rw [hupow]; exact isIntegral_algebraMap)
    refine Ideal.mem_span_singleton'.mpr ⟨⟨_, huint⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul]
    exact div_mul_cancel₀ _ hy0

/-- Membership in the ideal `y S` of `S = integralClosure R M` is detected by `q`-th powers:
`s ∈ y S` if and only if `s ^ q ∈ x R`. -/
private theorem mem_span_iff {q : ℕ} (hq : 0 < q)
    (hMq : ∀ a : M, ∃ k : FractionRing R, a ^ q = algebraMap (FractionRing R) M k)
    {x : R} {y : integralClosure R M} (hy : (y : M) ^ q = algebraMap R M x)
    (s : integralClosure R M) :
    s ∈ Ideal.span {y} ↔ ∃ r : R, (s : M) ^ q = algebraMap R M (x * r) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero] at hy
    have hy0 : (y : M) = 0 := pow_eq_zero_iff hq.ne' |>.mp hy
    constructor
    · rintro hs
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hs
      exact ⟨0, by rw [Subalgebra.coe_mul, hy0, mul_zero, zero_pow hq.ne', zero_mul, map_zero]⟩
    · rintro ⟨r, hr⟩
      rw [zero_mul, map_zero] at hr
      have hs0 : s = 0 := Subtype.ext (by simpa using pow_eq_zero_iff hq.ne' |>.mp hr)
      exact hs0 ▸ Submodule.zero_mem _
  exact mem_span_singleton_iff_exists_pow_eq hq hMq hy s hx

section Prime

variable {q : ℕ} (hq : 0 < q)
  (hMq : ∀ a : M, ∃ k : FractionRing R, a ^ q = algebraMap (FractionRing R) M k)
  {x : R} (hp : (Ideal.span {x}).IsPrime)
  {y : integralClosure R M} (hy : (y : M) ^ q = algebraMap R M x)

include hq hMq hp hy

/-- The ideal `y S` is prime: its elements are the `s` with `s ^ q ∈ x R`, and `x R` is prime. -/
private theorem isPrime_span : (Ideal.span {y}).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_, ?_⟩
  · intro htop
    obtain ⟨r, hr⟩ := (mem_span_iff hq hMq hy 1).mp (htop ▸ Submodule.mem_top)
    rw [OneMemClass.coe_one, one_pow] at hr
    have h1 : (1 : R) = x * r :=
      algebraMap_inj (M := M) (show algebraMap R M 1 = algebraMap R M (x * r) by rw [map_one, hr])
    exact hp.ne_top (Ideal.span_singleton_eq_top.mpr (isUnit_iff_exists_inv.mpr ⟨r, h1.symm⟩))
  · intro a b hab
    obtain ⟨r, hr⟩ := (mem_span_iff hq hMq hy _).mp hab
    obtain ⟨ra, hra⟩ := exists_pow_eq hMq a
    obtain ⟨rb, hrb⟩ := exists_pow_eq hMq b
    have key : ra * rb = x * r := by
      apply algebraMap_inj (M := M)
      rw [map_mul, ← hra, ← hrb, ← mul_pow, ← Subalgebra.coe_mul, hr]
    have hmem : ra * rb ∈ Ideal.span {x} :=
      key ▸ Ideal.mem_span_singleton'.mpr ⟨r, mul_comm r x⟩
    rcases hp.mem_or_mem hmem with h | h
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
      exact Or.inl ((mem_span_iff hq hMq hy a).mpr ⟨c, by rw [hra, ← hc, mul_comm]⟩)
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
      exact Or.inr ((mem_span_iff hq hMq hy b).mpr ⟨c, by rw [hrb, ← hc, mul_comm]⟩)

/-- The prime `y S` of `S` lies over the prime `x R` of `R`. -/
private theorem comap_span :
    Ideal.comap (algebraMap R (integralClosure R M)) (Ideal.span {y}) = Ideal.span {x} := by
  have hcoe : ∀ r : R, ((algebraMap R (integralClosure R M) r : integralClosure R M) : M)
      = algebraMap R M r := fun r ↦ rfl
  ext r
  rw [Ideal.mem_comap, mem_span_iff hq hMq hy]
  constructor
  · rintro ⟨c, hc⟩
    rw [hcoe, ← map_pow] at hc
    have h : r ^ q = x * c := algebraMap_inj hc
    exact hp.mem_of_pow_mem q (h ▸ Ideal.mem_span_singleton'.mpr ⟨c, mul_comm c x⟩)
  · rintro hr
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by lia⟩
    refine ⟨c ^ (m + 1) * x ^ m, ?_⟩
    rw [hcoe, ← map_pow, ← hc]
    exact congrArg (algebraMap R M) (by ring)

end Prime

section Quotient

variable [IsNoetherianRing R] {x : R} (hp : (Ideal.span {x}).IsPrime)
  {y : integralClosure R M} [(Ideal.span {y}).LiesOver (Ideal.span {x})]

include hp
omit [IsIntegrallyClosed R]

/-- Elements of the integral closure of `R` in `M` whose classes modulo `y` are linearly independent
over `R ⧸ xR` are linearly independent over the field of fractions of `R`. -/
private theorem linearIndependent_of_quotient {ι : Type*} [Finite ι]
    (f : ι → integralClosure R M)
    (hLI : LinearIndependent (R ⧸ Ideal.span {x})
      fun i ↦ Ideal.Quotient.mk (Ideal.span {y}) (f i)) :
    LinearIndependent (FractionRing R) fun i ↦ (f i : M) := by
  have := Fintype.ofFinite ι
  rw [← LinearIndependent.iff_fractionRing R]
  refine LinearIndependent.map' (Fintype.linearIndependent_iff.2 fun a ha i₀ ↦ ?_)
    (integralClosure R M).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  by_contra hne
  obtain ⟨N, c, hc, i₁, hi₁⟩ := exists_pow_mul_not_mem hp a hne
  have hxN : algebraMap R (integralClosure R M) (x ^ N) ≠ 0 := fun h ↦ hne (by
    rw [hc i₀, algebraMap_inj (M := M) ((congrArg Subtype.val h).trans (map_zero _).symm),
      zero_mul])
  have hsum : ∑ i, c i • f i = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hxN
    simp only [← Algebra.smul_def, Finset.smul_sum, smul_smul, ← hc, ha]
  refine hi₁ (Ideal.Quotient.eq_zero_iff_mem.1 (Fintype.linearIndependent_iff.1 hLI
    (fun i ↦ Ideal.Quotient.mk _ (c i)) ?_ i₁))
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {y})) hsum
  rw [map_sum, map_zero] at h
  refine h ▸ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_mk_of_liesOver, Algebra.smul_def, map_mul]

end Quotient

attribute [local instance] FractionRing.liftAlgebra in
/-- Let `A ⊆ C` be domains with `A` Noetherian and N-2, such that the `q`-th power of each element
of `C` lies in `A`. If `C` has finite rank over `A`, then it is a finite `A`-module. -/
private theorem module_finite_of_isJapaneseRing {A C : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing C] [IsDomain C] [Algebra A C] [FaithfulSMul A C]
    (hA : IsJapaneseRing A) {q : ℕ} (hq : 0 < q) (hCq : ∀ t : C, ∃ a : A, t ^ q = algebraMap A C a)
    (hr : Module.rank A C < Cardinal.aleph0) : Module.Finite A C := by
  have : Algebra.IsIntegral A C := ⟨fun t ↦ by
    obtain ⟨a, ha⟩ := hCq t
    exact .of_pow hq (ha ▸ isIntegral_algebraMap)⟩
  have : FiniteDimensional (FractionRing A) (FractionRing C) := by
    refine Module.rank_lt_aleph0_iff.1 ?_
    rwa [Algebra.IsAlgebraic.rank_fractionRing]
  have := hA.finite (FractionRing C)
  let g : C →ₐ[A] integralClosure A (FractionRing C) :=
    (IsScalarTower.toAlgHom A C (FractionRing C)).codRestrict _
      fun t ↦ (Algebra.IsIntegral.isIntegral (R := A) t).algebraMap
  exact Module.Finite.of_injective g.toLinearMap
    fun u v h ↦ IsFractionRing.injective C (FractionRing C) (congrArg Subtype.val h)

section Residue

variable [IsNoetherianRing R] [FiniteDimensional (FractionRing R) M] {q : ℕ} (hq : 0 < q)
  (hMq : ∀ a : M, ∃ k : FractionRing R, a ^ q = algebraMap (FractionRing R) M k)
  {x : R} [(Ideal.span {x}).IsPrime] {y : integralClosure R M}
  [(Ideal.span {y}).IsPrime] [(Ideal.span {y}).LiesOver (Ideal.span {x})]

include hq hMq

/-- `S / y S` is a finite `R / x R`-module, where `S = integralClosure R M`: the `q`-th power of
every element of `S / y S` comes from `R / x R`, and a family in `S / y S` independent over
`R / x R` lifts to a `K`-independent family in `M`, so has at most `[M : K]` members. -/
private theorem module_finite_quotient (hJ : IsJapaneseRing (R ⧸ Ideal.span {x})) :
    Module.Finite (R ⧸ Ideal.span {x}) (integralClosure R M ⧸ Ideal.span {y}) := by
  classical
  refine module_finite_of_isJapaneseRing hJ hq ?_ ((rank_le (n := Module.finrank (FractionRing R) M)
    ?_).trans_lt Cardinal.natCast_lt_aleph0)
  · intro t
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨r, hr⟩ := exists_pow_eq hMq s
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver, ← map_pow]
    exact congrArg (Ideal.Quotient.mk (Ideal.span {y})) (Subtype.ext (by simpa using hr))
  · intro s hs
    choose g hg using fun i : s ↦ Ideal.Quotient.mk_surjective i.1
    have h : LinearIndependent (R ⧸ Ideal.span {x})
        fun i ↦ Ideal.Quotient.mk (Ideal.span {y}) (g i) := by simpa only [hg] using hs
    exact (Fintype.card_coe s).ge.trans
      (linearIndependent_of_quotient inferInstance g h).fintype_card_le_finrank

end Residue

section Filtration

variable {R : Type u} [CommRing R] {M : Type u} [Field M] [Algebra R M]

/-- `x S = y ^ q S` inside `S = integralClosure R M`, as `R`-submodules. -/
private theorem smul_top_eq {n : ℕ} {x : R} {y : integralClosure R M}
    (hy : (y : M) ^ n = algebraMap R M x) :
    (Ideal.span {x}) • (⊤ : Submodule R (integralClosure R M))
      = (Ideal.span {y ^ n}).restrictScalars R := by
  have hxy : algebraMap R (integralClosure R M) x = y ^ n := Subtype.ext (by simpa using hy.symm)
  refine le_antisymm (Submodule.smul_le.mpr ?_) ?_
  · intro r hr s _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hr
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap R (integralClosure R M) c * s, ?_⟩
    rw [Algebra.smul_def, ← hc, map_mul, hxy]
    ring
  · intro s hs
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hs
    rw [← ht, ← hxy, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top

/-- A quotient of a module by a submodule complemented by a finitely generated one is finite. -/
private theorem module_finite_quotient_of_fg_sup {N V : Submodule R (integralClosure R M)}
    (hVfg : V.FG) (hV : V ⊔ N = ⊤) : Module.Finite R (integralClosure R M ⧸ N) :=
  Module.finite_def.2 ((Submodule.map_mkQ_eq_top N V).2 (sup_comm V N ▸ hV) ▸ hVfg.map _)

/-- If a quotient of a module is finite, then the submodule is complemented by a finitely generated
one. -/
private theorem exists_fg_sup_eq_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) [Module.Finite R (M ⧸ N)] : ∃ V : Submodule R M, V.FG ∧ V ⊔ N = ⊤ := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R (M ⧸ N)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ f N.mkQ_surjective
  refine ⟨g.range, Module.Finite.iff_fg.1 inferInstance, ?_⟩
  rw [sup_comm, ← Submodule.map_mkQ_eq_top, ← LinearMap.range_comp, hg, LinearMap.range_eq_top.2 hf]

/-- The `y`-adic filtration: if `S = V + y S` with `V` finitely generated, then
`S = V + y V + ⋯ + y ^ (n-1) V + y ^ n S`, again with a finitely generated first part. -/
private theorem exists_fg_sup_pow (y : integralClosure R M)
    (h₁ : ∃ V : Submodule R (integralClosure R M), V.FG ∧
      V ⊔ (Ideal.span {y}).restrictScalars R = ⊤) (n : ℕ) :
    ∃ V : Submodule R (integralClosure R M), V.FG ∧
      V ⊔ (Ideal.span {y ^ n}).restrictScalars R = ⊤ := by
  induction n with
  | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
  | succ n ih =>
    obtain ⟨V, hVfg, hV⟩ := ih
    obtain ⟨V₁, hV₁fg, hV₁⟩ := h₁
    refine ⟨V₁ ⊔ Submodule.map (LinearMap.mulLeft R y) V, hV₁fg.sup (hVfg.map _),
      le_antisymm le_top fun s _ ↦ ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hV₁ ▸ Submodule.mem_top (x := s))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
    obtain ⟨a', ha', b', hb', hab'⟩ := Submodule.mem_sup.mp (hV ▸ Submodule.mem_top (x := c))
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hb'
    refine Submodule.mem_sup.mpr ⟨a + y * a', Submodule.add_mem _ (Submodule.mem_sup_left ha)
      (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨a', ha', rfl⟩)), d * y ^ (n + 1),
      Ideal.mem_span_singleton'.mpr ⟨d, rfl⟩, ?_⟩
    rw [← hab, ← hc, ← hab', ← hd]
    ring

end Filtration

section Main

variable [IsNoetherianRing R] [FiniteDimensional (FractionRing R) M] {q : ℕ} (hq : 0 < q)
  (hMq : ∀ a : M, ∃ k : FractionRing R, a ^ q = algebraMap (FractionRing R) M k)
  {x : R} [(Ideal.span {x}).IsPrime] [IsPrecomplete (Ideal.span {x}) R]
  {y : integralClosure R M} (hy : (y : M) ^ q = algebraMap R M x)

include hq hMq hy

omit hy [IsPrecomplete (Ideal.span {x}) R] [FiniteDimensional (FractionRing R) M] in
/-- The intersection of the `xⁿ S` is zero. -/
private theorem iInf_pow_smul_top_eq_bot :
    ⨅ n : ℕ, (Ideal.span {x}) ^ n • (⊤ : Submodule R (integralClosure R M)) = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ ?_
  obtain ⟨r, hr⟩ := exists_pow_eq hMq f
  have hr0 : r = 0 := by
    refine eq_zero_of_forall_pow_dvd (x := x) inferInstance fun n ↦ ?_
    have hfn := (Submodule.mem_iInf _).1 hf n
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hfn
    obtain ⟨t, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hfn
    obtain ⟨s, hs⟩ := exists_pow_eq hMq t
    have h : r = (x ^ n) ^ q * s := algebraMap_inj (M := M) (by
      rw [← hr, map_mul, ← hs, SetLike.val_smul, Algebra.smul_def, mul_pow, map_pow _ (x ^ n)])
    exact h ▸ (dvd_pow_self _ hq.ne').mul_right s
  have : (f : M) ^ q = 0 := by rw [hr, hr0, map_zero]
  exact Subtype.ext (eq_zero_of_pow_eq_zero this)

/-- Let `x R` be prime with `R / x R` Japanese, and `R` be `x`-adically precomplete. If the `q`-th
power of every element of `M` lies in `K` and `x` is a `q`-th power in `M`, then the integral
closure of `R` in `M` is a finite `R`-module. -/
private theorem module_finite_integralClosure (hJ : IsJapaneseRing (R ⧸ Ideal.span {x})) :
    Module.Finite R (integralClosure R M) := by
  have : (Ideal.span {y}).IsPrime := isPrime_span hq hMq inferInstance hy
  have : (Ideal.span {y}).LiesOver (Ideal.span {x}) :=
    ⟨(comap_span hq hMq inferInstance hy).symm⟩
  have := module_finite_quotient hq hMq (y := y) hJ
  have : Module.Finite R (integralClosure R M ⧸ Ideal.span {y}) := .trans (R ⧸ Ideal.span {x}) _
  have : Module.Finite R (integralClosure R M ⧸ (Ideal.span {y}).restrictScalars R) :=
    .equiv (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {y})).symm
  obtain ⟨V, hVfg, hV⟩ := exists_fg_sup_pow y (exists_fg_sup_eq_top _) q
  have : Module.Finite R (integralClosure R M ⧸
      (Ideal.span {x}) • (⊤ : Submodule R (integralClosure R M))) := by
    rw [smul_top_eq hy]
    exact module_finite_quotient_of_fg_sup hVfg hV
  exact Module.Finite.of_iInf_pow_smul_top_eq_bot_of_finite_quotient_smul_top (Ideal.span {x})
    (iInf_pow_smul_top_eq_bot hq hMq) (Module.Finite.of_restrictScalars_finite R _ _)

end Main

section Descent

/-- Let `F` be a finite extension of `L` in which `x` has a `q`-th root and whose `q`-th powers all
lie in `K`. Then the integral closure of `R` in `L` is finite. -/
private theorem module_finite_of_intermediateField {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {x : R} [(Ideal.span {x}).IsPrime]
    [IsPrecomplete (Ideal.span {x}) R] (hJ : IsJapaneseRing (R ⧸ Ideal.span {x})) {L Ω : Type u}
    [Field L] [Algebra (FractionRing R) L] [Algebra R L] [FiniteDimensional (FractionRing R) L]
    [Field Ω] [Algebra L Ω] [Algebra (FractionRing R) Ω] [Algebra R Ω]
    [IsScalarTower R (FractionRing R) Ω] [IsScalarTower (FractionRing R) L Ω]
    [IsScalarTower R L Ω] (F : IntermediateField L Ω) [FiniteDimensional L F] {q : ℕ} (hq : 0 < q)
    (hFq : ∀ a : F, ∃ k : FractionRing R, (a : Ω) ^ q = algebraMap (FractionRing R) Ω k) (y : F)
    (hy : (y : Ω) ^ q = algebraMap R Ω x) :
    Module.Finite R (integralClosure R L) := by
  have i4 : IsScalarTower R L ↥F := IntermediateField.isScalarTower F
  have i5 : IsScalarTower (FractionRing R) L ↥F := IntermediateField.isScalarTower F
  have i6 : FiniteDimensional (FractionRing R) ↥F := Module.Finite.trans L ↥F
  have c1 : ∀ r : R, ((algebraMap R ↥F r : ↥F) : Ω) = algebraMap R Ω r := fun _ ↦ rfl
  have c2 : ∀ k : FractionRing R, ((algebraMap (FractionRing R) ↥F k : ↥F) : Ω)
      = algebraMap (FractionRing R) Ω k := fun _ ↦ rfl
  have i3 : IsScalarTower R (FractionRing R) ↥F := IsScalarTower.of_algebraMap_eq fun r ↦
    Subtype.ext (by rw [c1, c2, IsScalarTower.algebraMap_apply R (FractionRing R) Ω])
  have hFq' : ∀ a : ↥F, ∃ k : FractionRing R, a ^ q = algebraMap (FractionRing R) ↥F k := by
    intro a
    obtain ⟨k, hk⟩ := hFq a
    exact ⟨k, Subtype.ext (by rw [c2]; simpa using hk)⟩
  have hy' : y ^ q = algebraMap R ↥F x := Subtype.ext (by rw [c1]; simpa using hy)
  have hyint : IsIntegral R y := IsIntegral.of_pow hq (by rw [hy']; exact isIntegral_algebraMap)
  exact module_finite_integralClosure_of_injective (IsScalarTower.toAlgHom R L ↥F)
    (algebraMap L ↥F).injective
    (module_finite_integralClosure (M := ↥F) hq hFq' (y := ⟨y, hyint⟩) (by simpa using hy') hJ)

end Descent

private theorem exists_pow_eq_algebraMap_of_mem_adjoin {R : Type u} [CommRing R] [IsDomain R]
    (x : R) (L : Type u) [Field L] [Algebra R L] [Algebra (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L] [IsPurelyInseparable (FractionRing R) L]
    [t1 : IsScalarTower R (FractionRing R) (AlgebraicClosure L)]
    [hexpΩ : ExpChar (AlgebraicClosure L) (ringExpChar (FractionRing R))]
    (hLq : ∀ a : L, ∃ k : FractionRing R, a ^ ringExpChar (FractionRing R) ^
    IsPurelyInseparable.exponent (FractionRing R) L = algebraMap (FractionRing R) L k)
    (y : AlgebraicClosure L)
    (hy : y ^ ringExpChar (FractionRing R) ^ IsPurelyInseparable.exponent (FractionRing R) L =
    (algebraMap R (AlgebraicClosure L)) x) :
    ∀ a ∈ IntermediateField.adjoin L ({y} : Set (AlgebraicClosure L)), ∃ k : FractionRing R,
      a ^ ringExpChar (FractionRing R) ^ IsPurelyInseparable.exponent (FractionRing R) L =
      algebraMap (FractionRing R) (AlgebraicClosure L) k := by
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem z hz =>
    refine ⟨algebraMap R (FractionRing R) x, ?_⟩
    rw [Set.mem_singleton_iff.mp hz, hy,
      IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure L)]
  | algebraMap z =>
    obtain ⟨k, hk⟩ := hLq z
    exact ⟨k, by rw [← map_pow, hk, ← IsScalarTower.algebraMap_apply]⟩
  | add z w _ _ ihz ihw =>
    obtain ⟨k₁, h₁⟩ := ihz
    obtain ⟨k₂, h₂⟩ := ihw
    exact ⟨k₁ + k₂, by rw [add_pow_expChar_pow, h₁, h₂, map_add]⟩
  | inv z _ ihz =>
    obtain ⟨k, hk⟩ := ihz
    exact ⟨k⁻¹, by rw [inv_pow, hk, map_inv₀]⟩
  | mul z w _ _ ihz ihw =>
    obtain ⟨k₁, h₁⟩ := ihz
    obtain ⟨k₂, h₂⟩ := ihw
    exact ⟨k₁ * k₂, by rw [mul_pow, h₁, h₂, map_mul]⟩

private theorem module_finite_integralClosure_of_isPurelyInseparable_of_quotient {R : Type u}
    [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (x : R) [(Ideal.span {x}).IsPrime]
    [IsPrecomplete (Ideal.span {x}) R] (h : IsJapaneseRing (R ⧸ Ideal.span {x})) (L : Type u)
    [Field L] [Algebra R L] [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L] [IsPurelyInseparable (FractionRing R) L]
    [hexp : ExpChar (FractionRing R) (ringExpChar (FractionRing R))] :
    Module.Finite R ↥(integralClosure R L) := by
  have t1 : IsScalarTower R (FractionRing R) (AlgebraicClosure L) :=
    IsScalarTower.to₁₂₄ R (FractionRing R) L (AlgebraicClosure L)
  have t2 : IsScalarTower R L (AlgebraicClosure L) :=
    IsScalarTower.to₁₃₄ R (FractionRing R) L (AlgebraicClosure L)
  have hexpΩ : ExpChar (AlgebraicClosure L) (ringExpChar (FractionRing R)) :=
    expChar_of_injective_algebraMap
      (FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure L)) _
  have hLq : ∀ a : L, ∃ k : FractionRing R,
      a ^ ringExpChar (FractionRing R) ^ IsPurelyInseparable.exponent (FractionRing R) L
        = algebraMap (FractionRing R) L k := by
    intro a
    obtain ⟨k, hk⟩ := IsPurelyInseparable.exponent_def (K := FractionRing R) a
    exact ⟨k, hk.symm⟩
  have hq : 0 < ringExpChar (FractionRing R) ^ IsPurelyInseparable.exponent (FractionRing R) L :=
    pow_pos (expChar_pos (FractionRing R) (ringExpChar (FractionRing R))) _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap R (AlgebraicClosure L) x) hq
  have hyint : IsIntegral L y := IsIntegral.of_pow hq (by
    rw [hy, IsScalarTower.algebraMap_apply R L (AlgebraicClosure L)]
    exact isIntegral_algebraMap)
  have key : ∀ a ∈ IntermediateField.adjoin L ({y} : Set (AlgebraicClosure L)),
      ∃ k : FractionRing R,
        a ^ ringExpChar (FractionRing R) ^ IsPurelyInseparable.exponent (FractionRing R) L
          = algebraMap (FractionRing R) (AlgebraicClosure L) k :=
    exists_pow_eq_algebraMap_of_mem_adjoin x L hLq y hy
  have : FiniteDimensional L (IntermediateField.adjoin L ({y} : Set (AlgebraicClosure L))) :=
    IntermediateField.adjoin.finiteDimensional hyint
  exact module_finite_of_intermediateField h
    (IntermediateField.adjoin L ({y} : Set (AlgebraicClosure L))) hq
    (fun a ↦ key a a.2) ⟨y, IntermediateField.mem_adjoin_simple_self L y⟩ hy

/-- Tate's theorem. Let `R` be a Noetherian integrally closed domain, and let `x ∈ R` generate a
prime ideal. If `R ⧸ xR` is N-2 and `R` is `x`-adically complete, then `R` is N-2. -/
@[stacks 032P, ega "0 23.1.3"]
theorem IsJapaneseRing.of_quotient_span_singleton {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (x : R) [(Ideal.span {x}).IsPrime]
    [IsPrecomplete (Ideal.span {x}) R] (h : IsJapaneseRing (R ⧸ Ideal.span {x})) :
    IsJapaneseRing R := by
  rw [isJapaneseRing_iff_finite_integralClosure_isPurelyInseparable]
  intro L _ _ _ _ _ _
  have hexp : ExpChar (FractionRing R) (ringExpChar (FractionRing R)) :=
    ringExpChar.expChar (FractionRing R)
  exact module_finite_integralClosure_of_isPurelyInseparable_of_quotient x h L
