/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Support/Finite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The support of a finite module over a Noetherian ring

Let `M` be a finite module over a Noetherian ring `R`.

## Main results

* `support_eq_closedPoint_iff_isFiniteLength`: for `R` local and `M ≠ 0`, the support of `M` is the
  closed point if and only if `M` has finite length.
* `exists_pow_smul_top_eq_bot_iff_support_subset`: a power of an ideal `I` kills `M` if and only if
  `Supp(M) ⊆ V(I)`.

## References

* [Stacks Project, Tag 00L5](https://stacks.math.columbia.edu/tag/00L5)
* [Stacks Project, Tag 00L6](https://stacks.math.columbia.edu/tag/00L6)
-/

@[expose] public section

/-- The support of a module isomorphic to `R ⧸ I` is the zero locus `V(I)`. -/
private theorem support_eq_zeroLocus_of_equiv_quotient {R : Type*} [CommRing R] {N : Type*}
    [AddCommGroup N] [Module R N] {I : Ideal R} (e : N ≃ₗ[R] R ⧸ I) :
    Module.support R N = PrimeSpectrum.zeroLocus (I : Set R) := by
  rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient]

open Module

/-- In a local ring, `V(𝔪)` is the closed point. -/
@[ega "I 1.1.7" "special case",
  ega "I 2.4.1" "partial",
  ega "I 2.4.5" "more general",
  ega "II 7.1.5" "a is closed"]
theorem zeroLocus_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] :
    PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal R : Set R) =
      {IsLocalRing.closedPoint R} := by
  apply le_antisymm
  · intro q hq
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_singleton_iff] at *
    exact PrimeSpectrum.ext (le_antisymm (IsLocalRing.le_maximalIdeal q.isPrime.ne_top) hq)
  · rintro q rfl
    exact fun x hx ↦ hx

/-- Over a local ring, the support of a simple module is the closed point. -/
theorem support_eq_closedPoint_of_isSimpleModule (R : Type*) [CommRing R] [IsLocalRing R]
    (S : Type*) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    support R S = {IsLocalRing.closedPoint R} := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R S›
  rw [support_eq_zeroLocus_of_equiv_quotient e, IsLocalRing.eq_maximalIdeal hI]
  exact zeroLocus_maximalIdeal

/-- The support of a nonzero module of finite length over a local ring is the closed point. -/
@[ega "0 16.1.10" "special case", ega "IV 4.7.7" "partial"]
theorem support_eq_closedPoint_of_isFiniteLength {R : Type*} [CommRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Nontrivial M]
    (h : IsFiniteLength R M) :
    Module.support R M = {IsLocalRing.closedPoint R} := by
  have hsub : ∀ {N : Type _} [AddCommGroup N] [Module R N], IsFiniteLength R N →
      support R N ⊆ {IsLocalRing.closedPoint R} := by
    intro N _ _ hN
    induction hN with
    | of_subsingleton => simp [Module.support_eq_empty_iff.mpr ‹_›]
    | of_simple_quotient K ih =>
        rename_i P _ _ Q _
        rw [Module.support_of_exact (LinearMap.exact_subtype_mkQ Q) Q.subtype_injective
          Q.mkQ_surjective]
        exact Set.union_subset ih (support_eq_closedPoint_of_isSimpleModule R _).subset
  refine (Set.subset_singleton_iff_eq.mp (hsub h)).resolve_left fun hempty ↦ ?_
  exact not_subsingleton M (Module.support_eq_empty_iff.mp hempty)

/-- If a module has support the closed point of a local ring, then any subquotient
isomorphic to `R ⧸ q` for a prime `q` is simple. -/
theorem isSimpleModule_of_equiv_quotientPrime {R : Type*} [CommRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (h : Module.support R M = {IsLocalRing.closedPoint R}) {N x : Submodule R M}
    {q : PrimeSpectrum R} (e : (↥x ⧸ N.submoduleOf x) ≃ₗ[R] R ⧸ q.asIdeal) :
    IsSimpleModule R (↥x ⧸ N.submoduleOf x) := by
  have hqmem : q ∈ support R (↥x ⧸ N.submoduleOf x) := by
    rw [support_eq_zeroLocus_of_equiv_quotient e]
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl
  have hmem : q ∈ ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) :=
    h ▸ support_submodule_subset x
      (Module.support_subset_of_surjective _ (Submodule.mkQ_surjective _) hqmem)
  have hmax : q.asIdeal.IsMaximal :=
    (Set.mem_singleton_iff.mp hmem) ▸ IsLocalRing.maximalIdeal.isMaximal R
  have : IsSimpleModule R (R ⧸ q.asIdeal) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨_, hmax, ⟨LinearEquiv.refl _ _⟩⟩
  exact IsSimpleModule.congr e

/-- A finite module over a Noetherian local ring whose support is the closed point has finite
length. -/
@[ega "0 16.1.10" "special case", ega "IV 4.7.7" "partial", sga "6 X 1.1.2" "special case"]
theorem isFiniteLength_of_support_eq_closedPoint {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Module.support R M = {IsLocalRing.closedPoint R}) :
    IsFiniteLength R M := by
  obtain ⟨s, hhead, hlast⟩ := IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime R M
  -- general claim by induction
  have key : ∀ (t : RelSeries {(N₁, N₂) : Submodule R M × Submodule R M |
      N₁.IsQuotientEquivQuotientPrime N₂}),
      t.head = ⊥ → IsFiniteLength R ↥(t.last) := by
    intro t
    induction t using RelSeries.inductionOn' with
    | singleton x =>
        intro hx
        rw [RelSeries.head_singleton] at hx
        rw [RelSeries.last_singleton, hx]
        exact IsFiniteLength.of_subsingleton
    | snoc p x hxr ih =>
        intro hhd
        rw [RelSeries.head_snoc] at hhd
        rw [RelSeries.last_snoc]
        obtain ⟨hle, q, ⟨e⟩⟩ := hxr
        have := isSimpleModule_of_equiv_quotientPrime h e
        exact IsFiniteLength.of_simple_quotient
          ((Submodule.submoduleOfEquivOfLe hle).symm.isFiniteLength (ih hhd))
  -- apply
  exact Submodule.topEquiv.isFiniteLength (hlast ▸ key s hhead)

/-- Over a Noetherian local ring `R` with maximal ideal `m`, a nonzero finite `R`-module `M` has
support equal to the singleton `{m}` if and only if `M` has finite length over `R`. -/
@[stacks 00L5,
  ega "0 16.1.10" "local ring case",
  ega "IV 4.7.7" "special case",
  sga "6 X 1.1.2" "special case"]
theorem support_eq_closedPoint_iff_isFiniteLength {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] :
    Module.support R M = {IsLocalRing.closedPoint R} ↔ IsFiniteLength R M :=
  -- The biconditional is exactly the two named directions above.
  ⟨isFiniteLength_of_support_eq_closedPoint, support_eq_closedPoint_of_isFiniteLength⟩

/-- For a finite module `M` over a Noetherian ring `R` and an ideal `I ⊆ R`, some power of `I`
annihilates `M` if and only if the support of `M` is contained in the zero locus of `I`. -/
@[stacks 00L6, ega "I 9.3.4" "affine case"]
theorem exists_pow_smul_top_eq_bot_iff_support_subset {R : Type*} {M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) :
    (∃ n : ℕ, (I ^ n) • (⊤ : Submodule R M) = ⊥) ↔
      Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) := by
  simp_rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
  refine ⟨fun ⟨n, hn⟩ x hx ↦ ⟨n, hn (Ideal.pow_mem_pow hx n)⟩, fun h ↦ ?_⟩
  exact Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian I)

/-- A finite module over a Noetherian local ring whose support is contained in the closed point
has finite length: either the support is empty, and the module vanishes, or it is the whole of
`{𝔪}` and `isFiniteLength_of_support_eq_closedPoint` applies. -/
theorem isFiniteLength_of_support_subset {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Module.support R M ⊆ {IsLocalRing.closedPoint R}) :
    IsFiniteLength R M := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact IsFiniteLength.of_subsingleton
  · exact isFiniteLength_of_support_eq_closedPoint
      (h.antisymm (Set.singleton_subset_iff.mpr (IsLocalRing.closedPoint_mem_support R M)))
