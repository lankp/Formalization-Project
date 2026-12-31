/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Associated primes of a tensor product with a flat module

Here `Ass` is the set of the primes that are the annihilator of an element.

## Main definitions

* `quotSMulEquivTensorQuot`: the isomorphism `N / IN ≃ N ⊗[R] R/I`.

## Main results

* `strictlyAssociatedPrimes_subset_of_injective`, `strictlyAssociatedPrimes_subset_union_of_exact`:
  for an exact sequence `0 → M' → M → M''`, `Ass(M') ⊆ Ass(M) ⊆ Ass(M') ∪ Ass(M'')`.
* `associatedPrimes_tensorProduct_subset_of_flat`: for `P` flat over a Noetherian ring `R` and `M` a
  finite `R`-module, `Ass_R(P ⊗ M) ⊆ Ass_R(M)`.
* `strictlyAssociatedPrimes_tensorProduct_of_flat`: for an `S`-module `N` flat over `R` and an
  `R`-module `M`, `⋃ Ass_S(N / 𝔭N) ⊆ Ass_S(N ⊗ M)`, the union over `𝔭 ∈ Ass_R(M)`, with equality if
  `R` is Noetherian.

## References

* [StacksProject 0312](https://stacks.math.columbia.edu/tag/0312)

## Tags

associated prime, flat module, tensor product, base change
-/

@[expose] public section

open TensorProduct

namespace DCAG.AssociatedPrimes.FlatBaseChange

section StrictlyAssociatedPrimes

variable {S : Type*} [CommRing S] {X Y Z : Type*} [AddCommGroup X] [Module S X] [AddCommGroup Y]
  [Module S Y] [AddCommGroup Z] [Module S Z]

/-- The annihilator of an element, spelled as a colon ideal. -/
private theorem mem_colon_bot_singleton {w : X} {s : S} :
    s ∈ (⊥ : Submodule S X).colon {w} ↔ s • w = 0 := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]

/-- An injective linear map does not change the annihilator of an element. -/
theorem colon_singleton_apply {f : X →ₗ[S] Y} (hf : Function.Injective f) (w : X) :
    (⊥ : Submodule S Y).colon {f w} = (⊥ : Submodule S X).colon {w} := by
  ext s
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul,
    map_eq_zero_iff f hf]

/-- Scaling by an element outside a prime annihilator does not change it. -/
private theorem colon_singleton_smul {q : Ideal S} (hq : q.IsPrime) {w : Y}
    (hw : (⊥ : Submodule S Y).colon {w} = q) {s : S} (hs : s ∉ q) :
    (⊥ : Submodule S Y).colon {s • w} = q := by
  ext t
  rw [mem_colon_bot_singleton, smul_smul, ← mem_colon_bot_singleton, hw]
  exact ⟨fun h ↦ (hq.mem_or_mem h).resolve_right hs, fun h ↦ Ideal.mul_mem_right _ _ h⟩

/-- An ideal is associated to `X` if and only if it is prime and the annihilator of an element of
`X`. -/
theorem _root_.mem_strictlyAssociatedPrimes_iff_colon_singleton {q : Ideal S} :
    q ∈ strictlyAssociatedPrimes S X ↔ q.IsPrime ∧ ∃ w : X, (⊥ : Submodule S X).colon {w} = q := by
  simp only [mem_strictlyAssociatedPrimes_iff, Submodule.colon_span]

/-- An injective linear map `X → Y` gives `Ass(X) ⊆ Ass(Y)`. -/
theorem _root_.strictlyAssociatedPrimes_subset_of_injective {f : X →ₗ[S] Y}
    (hf : Function.Injective f) :
    strictlyAssociatedPrimes S X ⊆ strictlyAssociatedPrimes S Y := by
  intro q hq
  obtain ⟨hq, w, hw⟩ := mem_strictlyAssociatedPrimes_iff_colon_singleton.mp hq
  exact mem_strictlyAssociatedPrimes_iff_colon_singleton.mpr
    ⟨hq, f w, (colon_singleton_apply hf w).trans hw⟩

/-- Associated primes, in the sense of Stacks 00LA over an arbitrary commutative ring, of the
middle term of a left exact sequence `0 → X → Y → Z` are associated primes of one of the ends. -/
theorem _root_.strictlyAssociatedPrimes_subset_union_of_exact {f : X →ₗ[S] Y} {g : Y →ₗ[S] Z}
    (hf : Function.Injective f) (h : Function.Exact f g) :
    strictlyAssociatedPrimes S Y ⊆ strictlyAssociatedPrimes S X ∪ strictlyAssociatedPrimes S Z := by
  intro q hq
  obtain ⟨hq, w, hw⟩ := mem_strictlyAssociatedPrimes_iff_colon_singleton.mp hq
  rw [Set.mem_union, mem_strictlyAssociatedPrimes_iff_colon_singleton,
    mem_strictlyAssociatedPrimes_iff_colon_singleton]
  by_cases hcase : ∃ s : S, s • w ∈ Set.range f ∧ s • w ≠ 0
  · obtain ⟨s, ⟨y, hy⟩, hne⟩ := hcase
    have hs : s ∉ q := fun hsq ↦
      hne (mem_colon_bot_singleton.mp (by rw [hw]; exact hsq))
    exact Or.inl ⟨hq, y, by
      rw [← colon_singleton_apply hf y, hy, colon_singleton_smul hq hw hs]⟩
  · push Not at hcase
    refine Or.inr ⟨hq, g w, ?_⟩
    ext t
    rw [mem_colon_bot_singleton, ← map_smul]
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · rw [← hw]
      exact mem_colon_bot_singleton.mpr (hcase t ((h (t • w)).mp ht))
    · rw [show t • w = 0 from mem_colon_bot_singleton.mp (by rw [hw]; exact ht), map_zero]

private theorem strictlyAssociatedPrimes_congr (e : X ≃ₗ[S] Y) : strictlyAssociatedPrimes S X =
    strictlyAssociatedPrimes S Y :=
  (strictlyAssociatedPrimes_subset_of_injective e.injective).antisymm
    (strictlyAssociatedPrimes_subset_of_injective e.symm.injective)

private theorem strictlyAssociatedPrimes_eq_empty [Subsingleton X] : strictlyAssociatedPrimes S X =
    ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨hq, w, hw⟩ ↦ hq.ne_top (hw ▸ by simp [Subsingleton.elim w 0])

end StrictlyAssociatedPrimes

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

section BaseChange

variable {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

/-- The `S`-linear base change of an `R`-linear map along `N` is the `R`-linear one. -/
theorem map_id_apply (f : M →ₗ[R] M') (z : N ⊗[R] M) :
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) f z
      = LinearMap.lTensor N f z := by
  induction z using TensorProduct.inductionOn with
  | tmul n m => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- For flat `N`, tensoring an injective map with `N` gives an injective map. -/
theorem injective_map_id [Module.Flat R N] {f : M →ₗ[R] M'} (hf : Function.Injective f) :
    Function.Injective
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) f) := by
  intro a b hab
  refine Module.Flat.lTensor_preserves_injective_linearMap f hf ?_
  rw [← map_id_apply (S := S) f a, ← map_id_apply (S := S) f b, hab]

private theorem exact_map_id [Module.Flat R N] {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''}
    (h : Function.Exact f g) :
    Function.Exact (TensorProduct.AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) f)
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) g) := by
  intro y
  rw [map_id_apply (S := S) g y]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact N h y).mp hy
    exact ⟨w, by rw [map_id_apply (S := S) f w, hw]⟩
  · rintro ⟨w, rfl⟩
    rw [map_id_apply (S := S) f w]
    exact (Module.Flat.lTensor_exact N h _).mpr ⟨w, rfl⟩

/-- The image of `N ⊗ A` in `N ⊗ M` grows with the submodule `A`. -/
theorem mem_range_map_subtype_of_le {A B : Submodule R M} (h : A ≤ B) {z : N ⊗[R] M}
    (hz : z ∈ LinearMap.range
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) A.subtype)) :
    z ∈ LinearMap.range
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) B.subtype) := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul n a => exact ⟨n ⊗ₜ ⟨(a : M), h a.2⟩, rfl⟩
  | add u v hu hv =>
      obtain ⟨u', hu'⟩ := hu
      obtain ⟨v', hv'⟩ := hv
      exact ⟨u' + v', by rw [map_add, hu', hv', ← map_add]⟩

/-- Every element of `N ⊗_R M` comes from `N ⊗_R M₀` for some finitely generated submodule
`M₀ ⊆ M`. -/
theorem exists_fg_mem_range (z : N ⊗[R] M) :
    ∃ M₀ : Submodule R M, M₀.FG ∧ z ∈ LinearMap.range
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) M₀.subtype) := by
  induction z using TensorProduct.inductionOn with
  | tmul n m => exact ⟨Submodule.span R {m}, Submodule.fg_span_singleton m,
      ⟨n ⊗ₜ ⟨m, Submodule.mem_span_singleton_self m⟩, rfl⟩⟩
  | add a b ha hb =>
      obtain ⟨A, hA, ha⟩ := ha
      obtain ⟨B, hB, hb⟩ := hb
      exact ⟨A ⊔ B, hA.sup hB, add_mem (mem_range_map_subtype_of_le le_sup_left ha)
        (mem_range_map_subtype_of_le le_sup_right hb)⟩

/-- For `N` flat over `R`, a prime of `S` associated to `N ⊗_R M` is already associated to
`N ⊗_R M₀` for some finite submodule `M₀ ⊆ M`. -/
private theorem exists_finite_submodule_mem_strictlyAssociatedPrimes [Module.Flat R N] {q : Ideal S}
    (hq : q ∈ strictlyAssociatedPrimes S (N ⊗[R] M)) :
    ∃ M₀ : Submodule R M, Module.Finite R ↥M₀ ∧ q ∈ strictlyAssociatedPrimes S (N ⊗[R] ↥M₀) := by
  obtain ⟨hqp, z, hz⟩ := mem_strictlyAssociatedPrimes_iff_colon_singleton.mp hq
  obtain ⟨M₀, hM₀, w, hw⟩ := exists_fg_mem_range (S := S) z
  refine ⟨M₀, Module.Finite.iff_fg.mpr hM₀, mem_strictlyAssociatedPrimes_iff_colon_singleton.mpr
    ⟨hqp, w, ?_⟩⟩
  rw [← hz, ← hw]
  exact (colon_singleton_apply (injective_map_id (S := S) (Submodule.injective_subtype M₀)) w).symm

end BaseChange

section QuotSMul

/-- An element of `N` dies in `N ⊗_R R/I` exactly when it lies in `IN`. -/
private theorem tmul_one_eq_zero_iff (I : Ideal R) (n : N) :
    n ⊗ₜ[R] (1 : R ⧸ I) = 0 ↔ n ∈ I • (⊤ : Submodule R N) := by
  rw [← TensorProduct.tensorQuotEquivQuotSMul_symm_mk I n, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero]

/-- The `S`-linear map `n ↦ n ⊗ 1` from `N` to `N ⊗_R R/I` has kernel `IN`. -/
theorem ker_mk_flip_one (I : Ideal R) :
    LinearMap.ker ((TensorProduct.AlgebraTensorModule.mk R S N (R ⧸ I)).flip 1)
      = I.map (algebraMap R S) • (⊤ : Submodule S N) :=
  Submodule.ext fun n ↦ (tmul_one_eq_zero_iff I n).trans (by
    rw [← Submodule.restrictScalars_mem R (I.map _ • _), Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top])

/-- The `S`-linear map `n ↦ n ⊗ 1` from `N` to `N ⊗_R R/I` is surjective. -/
private theorem surjective_mk_flip_one (I : Ideal R) :
    Function.Surjective ((TensorProduct.AlgebraTensorModule.mk R S N (R ⧸ I)).flip 1) := fun z ↦ by
  obtain ⟨n, hn⟩ := ((TensorProduct.tensorQuotEquivQuotSMul N I).symm.surjective.comp
    (Submodule.mkQ_surjective (I • (⊤ : Submodule R N)))) z
  exact ⟨n, by simpa [TensorProduct.tensorQuotEquivQuotSMul_symm_mk] using hn⟩

/-- The `S`-linear isomorphism `N / IN ≃ N ⊗_R R/I` sending the class of `n` to `n ⊗ 1`. -/
noncomputable def quotSMulEquivTensorQuot (I : Ideal R) :
    (N ⧸ (I.map (algebraMap R S) • (⊤ : Submodule S N))) ≃ₗ[S] N ⊗[R] (R ⧸ I) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _ ((TensorProduct.AlgebraTensorModule.mk R S N (R ⧸ I)).flip 1)
      (ker_mk_flip_one I).ge)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ (ker_mk_flip_one I).symm),
      by
        rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]
        exact surjective_mk_flip_one I⟩

/-- `N / IN` and `N ⊗_R R/I` have the same associated primes. -/
private theorem strictlyAssociatedPrimes_quotSMul_eq (I : Ideal R) :
    strictlyAssociatedPrimes S (N ⧸ (I.map (algebraMap R S) • (⊤ : Submodule S N))) =
      strictlyAssociatedPrimes S (N ⊗[R] (R ⧸ I)) :=
  strictlyAssociatedPrimes_congr (quotSMulEquivTensorQuot I)

/-- If `N` is flat over `R` and `R ⧸ I` embeds into `M`, then every prime of `S` associated to
`N / IN` is associated to `N ⊗_R M`. -/
private theorem strictlyAssociatedPrimes_quotSMul_subset_of_injective [Module.Flat R N]
    (I : Ideal R)
    {φ : (R ⧸ I) →ₗ[R] M} (hφ : Function.Injective φ) :
    strictlyAssociatedPrimes S (N ⧸ (I.map (algebraMap R S) • (⊤ : Submodule S N))) ⊆
      strictlyAssociatedPrimes S (N ⊗[R] M) := by
  rw [strictlyAssociatedPrimes_quotSMul_eq]
  exact strictlyAssociatedPrimes_subset_of_injective (injective_map_id (S := S) hφ)

end QuotSMul

/-- An element of `M` whose annihilator is `p` gives an injection `R ⧸ p → M`. -/
theorem exists_injective_of_colon_eq {p : Ideal R} {m : M}
    (hm : (⊥ : Submodule R M).colon {m} = p) :
    ∃ φ : (R ⧸ p) →ₗ[R] M, Function.Injective φ :=
  have h : p = LinearMap.ker (LinearMap.toSpanSingleton R M m) := by
    rw [← hm]; ext r; simp [LinearMap.toSpanSingleton, Submodule.mem_colon_singleton]
  ⟨p.liftQ _ h.le, LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ h)⟩

/-- For `N` flat over `R`, every prime of `S` associated to `N / 𝔭N`, for `𝔭` a prime that is the
annihilator of an element of `M`, is associated to `N ⊗_R M`. -/
private theorem iUnion_strictlyAssociatedPrimes_subset [Module.Flat R N] :
    (⋃ p ∈ strictlyAssociatedPrimes R M, strictlyAssociatedPrimes S
      (N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N)))) ⊆
      strictlyAssociatedPrimes S (N ⊗[R] M) := by
  refine Set.iUnion₂_subset fun p hp ↦ ?_
  obtain ⟨-, m, hm⟩ := mem_strictlyAssociatedPrimes_iff_colon_singleton.mp hp
  obtain ⟨φ, hφ⟩ := exists_injective_of_colon_eq hm
  exact strictlyAssociatedPrimes_quotSMul_subset_of_injective p hφ

/-- For `N` flat over a Noetherian ring `R`, every prime of `S` associated to `N / 𝔭N`, for
`𝔭 ∈ associatedPrimes R M`, is associated to `N ⊗_R M`. -/
private theorem iUnion_subset_of_isNoetherianRing [Module.Flat R N] (h : IsNoetherianRing R) :
    (⋃ p ∈ associatedPrimes R M,
        strictlyAssociatedPrimes S (N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N)))) ⊆
      strictlyAssociatedPrimes S (N ⊗[R] M) := by
  refine Set.iUnion₂_subset fun p hp ↦ ?_
  obtain ⟨φ, hφ⟩ := ((isAssociatedPrime_iff_exists_injective_linearMap p M).mp hp).2
  exact strictlyAssociatedPrimes_quotSMul_subset_of_injective p hφ

/-- Restriction of scalars along `R → S` contracts an associated prime of an `S`-module to an
associated prime of the same module over `R`. -/
@[ega "IV 3.1.10.1" "Contraction inclusion"]
theorem comap_mem_associatedPrimes {X : Type*} [AddCommGroup X] [Module S X] [Module R X]
    [IsScalarTower R S X] {q : Ideal S} (hq : q ∈ associatedPrimes S X) :
    q.comap (algebraMap R S) ∈ associatedPrimes R X := by
  obtain ⟨hqp, z, hz⟩ := hq
  refine ⟨hqp.comap _, z, ?_⟩
  have hcolon : (⊥ : Submodule R X).colon {z}
      = ((⊥ : Submodule S X).colon {z}).comap (algebraMap R S) := by
    ext r
    simp [Ideal.mem_comap, Submodule.mem_colon_singleton, algebraMap_smul]
  rw [hcolon, ← Ideal.comap_radical, ← hz]

section FlatDescent

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- Over a Noetherian ring, an ideal that is not an associated prime of a finite module `M`
contains an element lying in no associated prime of `M` below it. -/
private theorem exists_mem_notMem_of_notMem_associatedPrimes [IsNoetherianRing R]
    [Module.Finite R M] {q : Ideal R} (hqM : q ∉ associatedPrimes R M) :
    ∃ x ∈ q, ∀ p ∈ associatedPrimes R M, p ≤ q → x ∉ p := by
  have hfin : {p ∈ associatedPrimes R M | p ≤ q}.Finite :=
    (associatedPrimes.finite R M).subset fun p hp ↦ hp.1
  have hnot : ¬ ((q : Set R) ⊆ ⋃ p ∈ {p ∈ associatedPrimes R M | p ≤ q}, (p : Set R)) := by
    rw [Ideal.subset_union_prime_finite hfin ⊥ ⊥ fun p hp _ _ ↦ hp.1.1]
    rintro ⟨p, hp, hle⟩
    exact hqM (le_antisymm hp.2 hle ▸ hp.1)
  obtain ⟨x, hxq, hx⟩ := Set.not_subset.mp hnot
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hx
  exact ⟨x, hxq, fun p hp hpq ↦ hx p ⟨hp, hpq⟩⟩

/-- If no associated prime of a finite module `M` below `q` contains `y`, then the kernel of
multiplication by `y` on `M` is killed by an element outside `q`. -/
private theorem exists_notMem_mem_annihilator_ker [IsNoetherianRing R] [Module.Finite R M]
    {q : Ideal R} [q.IsPrime] {y : R} (hy : ∀ p ∈ associatedPrimes R M, p ≤ q → y ∉ p) :
    ∃ t ∉ q, t ∈ Module.annihilator R
      ↥(LinearMap.ker (y • LinearMap.id : M →ₗ[R] M)) := by
  have hyK : y ∈ Module.annihilator R ↥(LinearMap.ker (y • LinearMap.id : M →ₗ[R] M)) :=
    Module.mem_annihilator.mpr fun k ↦
      Subtype.ext (k.2 : (y • LinearMap.id : M →ₗ[R] M) (k : M) = 0)
  have hann : ¬ Module.annihilator R
      ↥(LinearMap.ker (y • LinearMap.id : M →ₗ[R] M)) ≤ q := fun hle ↦ by
    obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hle
    exact hy p (associatedPrimes.subset_of_injective (f := (LinearMap.ker
        (y • LinearMap.id : M →ₗ[R] M)).subtype) (Submodule.injective_subtype _)
      (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R _ hp))
      hpq (hp.1.2 hyK)
  obtain ⟨t, ht, htq⟩ := Set.not_subset.mp hann
  exact ⟨t, htq, ht⟩

/-- If `P` is flat over `R`, then anything killing `ker(y : M → M)` kills every element of
`P ⊗_R M` that `y` kills. -/
theorem smul_eq_zero_of_mem_annihilator_ker [Module.Flat R P] {y t : R}
    (ht : t ∈ Module.annihilator R ↥(LinearMap.ker (y • LinearMap.id : M →ₗ[R] M)))
    {z : P ⊗[R] M} (hz : y • z = 0) : t • z = 0 := by
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact P
    (LinearMap.exact_subtype_ker_map (y • LinearMap.id : M →ₗ[R] M)) z).mp (by
      rw [LinearMap.lTensor_smul, LinearMap.lTensor_id]; simpa using hz)
  have htw : t • w = 0 := by
    have hzero : (t • LinearMap.id : ↥(LinearMap.ker
        (y • LinearMap.id : M →ₗ[R] M)) →ₗ[R] _) = 0 :=
      LinearMap.ext fun k ↦ Module.mem_annihilator.mp ht k
    rw [show t • w = LinearMap.lTensor P (t • LinearMap.id) w by
      rw [LinearMap.lTensor_smul, LinearMap.lTensor_id]; rfl, hzero]
    simp
  rw [← hw, ← map_smul, htw, map_zero]

/-- Associated primes descend along a flat base change: if `P` is a flat `R`-module and `M` a
finite module over a Noetherian ring `R`, then every associated prime of `P ⊗_R M` is an
associated prime of `M`. -/
@[ega "IV 3.3.8" "special case"]
theorem associatedPrimes_tensorProduct_subset_of_flat [IsNoetherianRing R]
    [Module.Flat R P] [Module.Finite R M] :
    associatedPrimes R (P ⊗[R] M) ⊆ associatedPrimes R M := by
  rintro q ⟨hqp, z, hz⟩
  by_contra hqM
  obtain ⟨x, hxq, hx⟩ := exists_mem_notMem_of_notMem_associatedPrimes (M := M) hqM
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x ^ (n + 1) • z = 0 := by
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hz ▸ hxq)
    exact ⟨n, by
      rw [pow_succ, mul_comm, mul_smul,
        show x ^ n • z = 0 from by simpa using Submodule.mem_colon_singleton.mp hn, smul_zero]⟩
  obtain ⟨t, htq, ht⟩ := exists_notMem_mem_annihilator_ker (M := M) (q := q)
    fun p hp hpq hmem ↦ hx p hp hpq (hp.1.mem_of_pow_mem _ hmem)
  exact htq (hz ▸ Ideal.le_radical (Submodule.mem_colon_singleton.mpr (by
    simpa using smul_eq_zero_of_mem_annihilator_ker ht hn)))

end FlatDescent

/-- If `N` is flat over a Noetherian ring `R` and `X` is a finite `R`-module, then every prime of
`S` associated to `N ⊗_R X` is associated to `N ⊗_R R/𝔭` for some prime `𝔭` of `R`. -/
private theorem strictlyAssociatedPrimes_subset_iUnion_quotient [Module.Flat R N]
    [IsNoetherianRing R]
    (X : Type*) [AddCommGroup X] [Module R X] [Module.Finite R X] :
    strictlyAssociatedPrimes S (N ⊗[R] X) ⊆
      ⋃ p ∈ {p : Ideal R | p.IsPrime}, strictlyAssociatedPrimes S (N ⊗[R] (R ⧸ p)) := by
  induction ‹Module.Finite R X› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton Y =>
      have : Unique (N ⊗[R] Y) := TensorProduct.uniqueRight
      exact strictlyAssociatedPrimes_eq_empty.subset.trans (Set.empty_subset _)
  | quotient Y p e =>
      rw [strictlyAssociatedPrimes_congr (TensorProduct.AlgebraTensorModule.congr
        (LinearEquiv.refl S N) e)]
      exact Set.subset_biUnion_of_mem
        (u := fun p : Ideal R ↦ strictlyAssociatedPrimes S (N ⊗[R] (R ⧸ p))) p.2
  | exact Y₁ Y₂ Y₃ f g hf _ hfg h₁ h₃ =>
      exact (strictlyAssociatedPrimes_subset_union_of_exact (injective_map_id (S := S) hf)
        (exact_map_id (S := S) hfg)).trans (Set.union_subset h₁ h₃)

/-- For `N` flat over a Noetherian ring `R`, every prime of `S` associated to `N ⊗_R M` is
associated to `N / 𝔭N` for some `𝔭` associated to `M`. -/
private theorem subset_iUnion_of_isNoetherianRing [Module.Flat R N] (h : IsNoetherianRing R) :
    strictlyAssociatedPrimes S (N ⊗[R] M) ⊆
      ⋃ p ∈ associatedPrimes R M,
        strictlyAssociatedPrimes S (N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N))) := by
  intro q hq
  obtain ⟨M₀, _, hq₀⟩ := exists_finite_submodule_mem_strictlyAssociatedPrimes (S := S) hq
  obtain ⟨p, hp, hqp'⟩ := Set.mem_iUnion₂.mp
    (strictlyAssociatedPrimes_subset_iUnion_quotient (S := S) ↥M₀ hq₀)
  have hcp : q.comap (algebraMap R S) = p := by
    have h1 := associatedPrimes_tensorProduct_subset_of_flat (P := N) (M := R ⧸ p)
      (comap_mem_associatedPrimes (R := R) (IsStrictlyAssociatedPrime.isAssociatedPrime hqp'))
    rwa [associatedPrimes.eq_singleton_of_isPrimary hp.isPrimary, hp.radical,
      Set.mem_singleton_iff] at h1
  refine Set.mem_biUnion (associatedPrimes.subset_of_injective (f := M₀.subtype)
    (Submodule.injective_subtype _) (associatedPrimes_tensorProduct_subset_of_flat (P := N)
      (M := ↥M₀) (comap_mem_associatedPrimes (R := R)
        (IsStrictlyAssociatedPrime.isAssociatedPrime hq₀)))) ?_
  rw [strictlyAssociatedPrimes_quotSMul_eq (S := S) (N := N), hcp]
  exact hqp'

/-- Let `M` be an `R`-module and `N` an `S`-module that is flat over `R`. Then
`⋃_{𝔭 ∈ Ass_R(M)} Ass_S(N / 𝔭N) ⊆ Ass_S(N ⊗ M)`, with equality if `R` is Noetherian. Here `Ass` is
the set of the primes that are the annihilator of an element. -/
@[stacks 0312]
theorem _root_.strictlyAssociatedPrimes_tensorProduct_of_flat {R S M N : Type*} [CommRing R]
    [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
    [IsScalarTower R S N] [Module.Flat R N] :
    (⋃ p ∈ strictlyAssociatedPrimes R M, strictlyAssociatedPrimes S
      (N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N)))) ⊆
      strictlyAssociatedPrimes S (N ⊗[R] M) ∧
    (IsNoetherianRing R →
      strictlyAssociatedPrimes S (N ⊗[R] M) =
        ⋃ p ∈ associatedPrimes R M,
          strictlyAssociatedPrimes S (N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N)))) :=
  ⟨iUnion_strictlyAssociatedPrimes_subset, fun h ↦ (subset_iUnion_of_isNoetherianRing h).antisymm
    (iUnion_subset_of_isNoetherianRing h)⟩

end DCAG.AssociatedPrimes.FlatBaseChange
