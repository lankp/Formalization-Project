/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/FlatTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.RelativeAssassin
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Associated primes of a flat tensor product

## Main results

* `associatedPrimes.tensorProduct_of_flat_fiberRing`: for an `S`-module `N` flat over `R` and an
  `R`-module `M`, the primes of `S` associated to `N ⊗[R] M` contain the contractions of the primes
  associated to the fibres of `N` over the associated primes of `M`, with equality if `R` is
  Noetherian.

## References

* [Stacks Project, Tag 00E6](https://stacks.math.columbia.edu/tag/00E6)
* [Stacks Project, Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)
* [Stacks Project, Tag 05C2](https://stacks.math.columbia.edu/tag/05C2)
* [Stacks Project, Tag 05GB](https://stacks.math.columbia.edu/tag/05GB)
-/

@[expose] public section

open TensorProduct

namespace DCAG.AssociatedPrimes.FibreRings

universe u v w x

/-- Restriction of scalars along `R → S` contracts an associated prime of an `S`-module to an
associated prime of the same module over `R`. -/
@[ega "IV 3.1.10.1" "Contraction inclusion"]
private theorem comap_mem_associatedPrimes {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] {X : Type*} [AddCommGroup X] [Module S X] [Module R X] [IsScalarTower R S X]
    {q : Ideal S} (hq : q ∈ associatedPrimes S X) :
    q.comap (algebraMap R S) ∈ associatedPrimes R X := by
  obtain ⟨hqp, z, hz⟩ := hq
  refine ⟨hqp.comap _, z, ?_⟩
  have hcolon : (⊥ : Submodule R X).colon {z}
      = ((⊥ : Submodule S X).colon {z}).comap (algebraMap R S) := by
    ext r
    simp [Ideal.mem_comap, Submodule.mem_colon_singleton, algebraMap_smul]
  rw [hcolon, ← Ideal.comap_radical, ← hz]

section ResidueField

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A prime of a ring receiving the residue field `κ(𝔭)` contracts to `𝔭` along
`R → κ(𝔭) → A`: it contracts to a prime of a field, hence to `(0)`, whose preimage in `R` is the
kernel `𝔭` of `R → κ(𝔭)`. -/
private theorem comap_comp_algebraMap_residueField (p : Ideal R) [p.IsPrime] {A : Type*}
    [CommRing A] (f : p.ResidueField →+* A) (Q : Ideal A) [Q.IsPrime] :
    Q.comap (f.comp (algebraMap R p.ResidueField)) = p := by
  rw [← Ideal.comap_comap, (Ideal.eq_bot_or_top _).resolve_right (Ideal.comap_isPrime f Q).ne_top,
    ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

/-- A prime of the fibre ring `S ⊗_R κ(𝔭)` contracts to `𝔭` in `R`: the structure map
`R → S ⊗_R κ(𝔭)` is both `R → S → S ⊗_R κ(𝔭)` and `R → κ(𝔭) → S ⊗_R κ(𝔭)`. -/
public theorem comap_comap_algebraMap_fibre (p : Ideal R) [p.IsPrime]
    (Q : Ideal (S ⊗[R] p.ResidueField)) [Q.IsPrime] :
    (Q.comap (algebraMap S (S ⊗[R] p.ResidueField))).comap (algebraMap R S) = p := by
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq,
    ← (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := p.ResidueField)).comp_algebraMap]
  exact comap_comp_algebraMap_residueField p _ Q

end ResidueField

variable {R : Type u} {S : Type v} {M : Type w} {N : Type x} [CommRing R] [CommRing S]
  [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N]

section BaseChange

/-- An associated prime of `N ⊗_R M` is already an associated prime of `N ⊗_R M₀` for some
finitely generated submodule `M₀ ⊆ M`, flatness of `N` keeping the annihilator of the witness. -/
private theorem exists_fg_mem_associatedPrimes [Module.Flat R N] {q : Ideal S}
    (hq : q ∈ associatedPrimes S (N ⊗[R] M)) :
    ∃ M₀ : Submodule R M, M₀.FG ∧ q ∈ associatedPrimes S (N ⊗[R] ↥M₀) := by
  obtain ⟨hqp, z, hz⟩ := hq
  obtain ⟨M₀, hM₀, w, hw⟩ := FlatBaseChange.exists_fg_mem_range (S := S) z
  refine ⟨M₀, hM₀, hqp, w, ?_⟩
  rw [hz, ← hw, FlatBaseChange.colon_singleton_apply
    (FlatBaseChange.injective_map_id (S := S) (Submodule.injective_subtype M₀)) w]

end BaseChange

/-- A finite module has a copy in `Type (max u v)`, so an associated prime of `N ⊗_R Y` for a
finite `R`-module `Y` in any universe is an associated prime of `N ⊗_R X` for a finite `X` in that
one: a finite module is a quotient of some `Rⁿ`. -/
private theorem exists_finite_mem_associatedPrimes {Y : Type*} [AddCommGroup Y] [Module R Y]
    [Module.Finite R Y] {q : Ideal S} (hq : q ∈ associatedPrimes S (N ⊗[R] Y)) :
    ∃ (X : Type (max u v)) (_ : AddCommGroup X) (_ : Module R X) (_ : Module.Finite R X),
      q ∈ associatedPrimes S (N ⊗[R] X) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R Y
  refine ⟨ULift.{v} ((Fin n → R) ⧸ LinearMap.ker f), inferInstance, inferInstance,
    Module.Finite.equiv
      (ULift.moduleEquiv.trans (LinearMap.quotKerEquivOfSurjective f hf)).symm, ?_⟩
  exact (LinearEquiv.isAssociatedPrime_iff (TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl S N)
    (ULift.moduleEquiv.trans (LinearMap.quotKerEquivOfSurjective f hf)))).mpr hq

/-- `n ⊗ 1 = 0` in `N ⊗_R R/I` exactly when `n` lies in `IN`, which as an `S`-submodule of `N` is
`IS • N`. -/
private theorem tmul_one_eq_zero_iff (I : Ideal R) (n : N) :
    n ⊗ₜ[R] (1 : R ⧸ I) = 0 ↔ n ∈ I.map (algebraMap R S) • (⊤ : Submodule S N) := by
  rw [← Submodule.restrictScalars_mem R, Ideal.smul_restrictScalars, Submodule.restrictScalars_top,
    ← Submodule.Quotient.mk_eq_zero, ← TensorProduct.tensorQuotEquivQuotSMul_symm_mk I n,
    map_eq_zero_iff _ (TensorProduct.tensorQuotEquivQuotSMul N I).symm.injective]

/-- The kernel of `N → N ⊗_R M`, `n ↦ n ⊗ φ 1`, for `φ : R ⧸ I → M` injective and `N` flat over
`R`, is `IN`: the map is `n ⊗ 1 ↦ n ⊗ φ 1` after `N ≅ N ⊗_R R/I`, and flatness makes that
injective. -/
private theorem ker_mk_flip [Module.Flat R N] (I : Ideal R) (φ : (R ⧸ I) →ₗ[R] M)
    (hφ : Function.Injective φ) :
    LinearMap.ker ((TensorProduct.AlgebraTensorModule.mk R S N M).flip (φ 1))
      = I.map (algebraMap R S) • (⊤ : Submodule S N) := by
  ext n
  have h : (TensorProduct.AlgebraTensorModule.mk R S N M).flip (φ 1) n
      = LinearMap.lTensor N φ (n ⊗ₜ[R] (1 : R ⧸ I)) := rfl
  rw [LinearMap.mem_ker, h,
    map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap φ hφ),
    tmul_one_eq_zero_iff (S := S)]

/-- The map `X ⧸ p → Y` induced by `f : X → Y` is injective when `p` is exactly the kernel of
`f`. -/
private theorem injective_liftQ_of_ker_eq {X Y : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] {p : Submodule R X} {f : X →ₗ[R] Y}
    (hker : LinearMap.ker f = p) :
    Function.Injective (p.liftQ f hker.ge) :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hker.symm)

/-- Base change of an injection `R ⧸ I → M` along a flat `S`-module `N`: `N / IN` is an
`S`-submodule of `N ⊗_R M`, so every prime of `S` associated to `N / IN` is associated to
`N ⊗_R M`. -/
private theorem associatedPrimes_quot_subset [Module.Flat R N] (I : Ideal R)
    (φ : (R ⧸ I) →ₗ[R] M) (hφ : Function.Injective φ) :
    associatedPrimes S (N ⧸ (I.map (algebraMap R S) • (⊤ : Submodule S N))) ⊆
      associatedPrimes S (N ⊗[R] M) := by
  have hker := ker_mk_flip (S := S) (N := N) I φ hφ
  exact fun q hq => hq.map_of_injective
    ((I.map (algebraMap R S) • (⊤ : Submodule S N)).liftQ _ hker.ge)
    (injective_liftQ_of_ker_eq hker)

/-- A prime that *is* the annihilator of an `m ∈ M` (the reading of Tag 00LA) comes with an
injection `R ⧸ I → M`, namely `r ↦ r • m`. Unlike
`isAssociatedPrime_iff_exists_injective_linearMap` this needs no hypothesis on `R`. -/
private theorem exists_injective_of_colon_eq {I : Ideal R} {m : M}
    (hm : (⊥ : Submodule R M).colon {m} = I) :
    ∃ φ : (R ⧸ I) →ₗ[R] M, Function.Injective φ := by
  have hker : LinearMap.ker (LinearMap.toSpanSingleton R M m) = I := by
    rw [← hm]; ext r; simp [LinearMap.toSpanSingleton, Submodule.mem_colon_singleton]
  exact ⟨I.liftQ _ hker.ge,
    injective_liftQ_of_ker_eq hker⟩

/-- Tag 05GB (1) and (4): the fibre-ring description `A'` of the relative assassin agrees with the
description `A_fin` by the modules `N / 𝔭N`, for `N` flat over `R`. -/
private theorem fibreImage_eq_quot [Module.Flat R N] :
    {q : PrimeSpectrum S | ∃ Q : PrimeSpectrum
        (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField),
        Q.asIdeal ∈ associatedPrimes
          (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)
          ((S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) ⊗[S] N) ∧
        PrimeSpectrum.comap (algebraMap S
          (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)) Q = q}
      = {q : PrimeSpectrum S | q.asIdeal ∈ associatedPrimes S
          (N ⧸ ((PrimeSpectrum.comap (algebraMap R S) q).asIdeal.map (algebraMap R S) •
            (⊤ : Submodule S N)))} := by
  obtain ⟨e0, -, -, h4, -⟩ := Module.relativeAssassin_comparison R S N rfl rfl rfl rfl rfl rfl
  exact e0.symm.trans (h4 inferInstance).1

/-- Tag 05GB (5): over a Noetherian `R` and for `N` flat over `R`, the fibre-ring description `A'`
of the relative assassin agrees with the description `B_fin` by the modules `N ⊗_R M'` for finite
`M'`. -/
private theorem fibreImage_eq_tensorFinite [Module.Flat R N] (hR : IsNoetherianRing R) :
    {q : PrimeSpectrum S | ∃ Q : PrimeSpectrum
        (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField),
        Q.asIdeal ∈ associatedPrimes
          (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)
          ((S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) ⊗[S] N) ∧
        PrimeSpectrum.comap (algebraMap S
          (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)) Q = q}
      = {q : PrimeSpectrum S | ∃ (X : Type (max u v)) (_ : AddCommGroup X) (_ : Module R X)
          (_ : Module.Finite R X), q.asIdeal ∈ associatedPrimes S (N ⊗[R] X)} := by
  obtain ⟨-, -, -, -, h5⟩ := Module.relativeAssassin_comparison R S N rfl rfl rfl rfl rfl rfl
  obtain ⟨-, e1, e2, e3, -⟩ := h5 hR inferInstance
  exact e1.trans (e2.trans e3)

omit [Module R N] [IsScalarTower R S N] in
/-- A prime of `S` in the image of the fibre over `𝔭` is described by the fibre over its own
contraction: the two agree once the contraction has been computed. -/
private theorem mem_fibreImage {q : PrimeSpectrum S} (t : PrimeSpectrum R)
    (ht : PrimeSpectrum.comap (algebraMap R S) q = t)
    (Q : PrimeSpectrum (S ⊗[R] t.asIdeal.ResidueField))
    (hQ : Q.asIdeal ∈ associatedPrimes (S ⊗[R] t.asIdeal.ResidueField)
      ((S ⊗[R] t.asIdeal.ResidueField) ⊗[S] N))
    (hQq : PrimeSpectrum.comap (algebraMap S (S ⊗[R] t.asIdeal.ResidueField)) Q = q) :
    ∃ Q' : PrimeSpectrum
      (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField),
      Q'.asIdeal ∈ associatedPrimes
        (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)
        ((S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) ⊗[S] N) ∧
      PrimeSpectrum.comap (algebraMap S
        (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)) Q' = q := by
  subst ht
  exact ⟨Q, hQ, hQq⟩

/-- The image in `Spec(S)` of the primes associated to the fibre module at a prime `𝔭` which comes
with an injection `R/𝔭 → M` consists of primes associated to `N ⊗_R M`. -/
private theorem image_subset_of_injective [Module.Flat R N] (p : PrimeSpectrum R)
    (φ : (R ⧸ p.asIdeal) →ₗ[R] M) (hφ : Function.Injective φ) :
    PrimeSpectrum.comap (algebraMap S (S ⊗[R] p.asIdeal.ResidueField)) ''
      {Q | Q.asIdeal ∈ associatedPrimes (S ⊗[R] p.asIdeal.ResidueField)
        ((S ⊗[R] p.asIdeal.ResidueField) ⊗[S] N)} ⊆
      {q : PrimeSpectrum S | q.asIdeal ∈ associatedPrimes S (N ⊗[R] M)} := by
  rintro q ⟨Q, hQ, rfl⟩
  have hp : PrimeSpectrum.comap (algebraMap R S)
      (PrimeSpectrum.comap (algebraMap S (S ⊗[R] p.asIdeal.ResidueField)) Q) = p :=
    PrimeSpectrum.ext (comap_comap_algebraMap_fibre p.asIdeal Q.asIdeal)
  have h1 := (Set.ext_iff.mp (fibreImage_eq_quot (R := R) (S := S) (N := N))
    (PrimeSpectrum.comap (algebraMap S (S ⊗[R] p.asIdeal.ResidueField)) Q)).mp
      (mem_fibreImage p hp Q hQ rfl)
  rw [Set.mem_ofPred_eq, hp] at h1
  exact associatedPrimes_quot_subset p.asIdeal φ hφ h1

/-- The radical analogue of Stacks Tag 05C2. Let `R → S` be a ring map, let `M` be an `R`-module
and let `N` be an `S`-module which is flat as an `R`-module. Viewing `Spec(S ⊗_R κ(𝔭))` as a
subset of `Spec(S)` (Tag 00E6), we have
`Ass_S(N ⊗_R M) ⊇ ⋃_{𝔭 ∈ Ass_R(M)} Ass_{S ⊗_R κ(𝔭)}(N ⊗_R κ(𝔭))`,
and this inclusion is an equality if `R` is Noetherian. Here `Ass_S` and `Ass_{S ⊗_R κ(𝔭)}` are
Mathlib's `associatedPrimes`, the primes equal to the *radical* of the annihilator of an element,
which differs from the `Ass` of Tag 00LA over a non-Noetherian ring; the index set of the first
assertion is the set of Tag 00LA, and that of the second Mathlib's `associatedPrimes R M`, which
agrees with it over the Noetherian `R`. Tag 05C2 itself, with the annihilator `Ass` of Tag 00LA on
every side, is `assStacks_tensorProduct_of_flat_fiberRing`. -/
@[ega "IV 3.3.1" "affine case", ega "IV 3.3.6" "affine case, X = S"]
public theorem _root_.associatedPrimes.tensorProduct_of_flat_fiberRing {R S M N : Type*}
    [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] [Module.Flat R N] :
    (⋃ p ∈ {p : PrimeSpectrum R | ∃ m : M, (⊥ : Submodule R M).colon {m} = p.asIdeal},
        PrimeSpectrum.comap (algebraMap S (S ⊗[R] p.asIdeal.ResidueField)) ''
          {Q | Q.asIdeal ∈ associatedPrimes (S ⊗[R] p.asIdeal.ResidueField)
            ((S ⊗[R] p.asIdeal.ResidueField) ⊗[S] N)}) ⊆
      {q : PrimeSpectrum S | q.asIdeal ∈ associatedPrimes S (N ⊗[R] M)} ∧
    (IsNoetherianRing R →
      {q : PrimeSpectrum S | q.asIdeal ∈ associatedPrimes S (N ⊗[R] M)} =
        ⋃ p ∈ {p : PrimeSpectrum R | p.asIdeal ∈ associatedPrimes R M},
          PrimeSpectrum.comap (algebraMap S (S ⊗[R] p.asIdeal.ResidueField)) ''
            {Q | Q.asIdeal ∈ associatedPrimes (S ⊗[R] p.asIdeal.ResidueField)
              ((S ⊗[R] p.asIdeal.ResidueField) ⊗[S] N)}) := by
  refine ⟨Set.iUnion₂_subset fun p hp => ?_, fun hR => ?_⟩
  · obtain ⟨m, hm⟩ := hp
    obtain ⟨φ, hφ⟩ := exists_injective_of_colon_eq hm
    exact image_subset_of_injective p φ hφ
  · have := hR
    refine Set.Subset.antisymm (fun q hq => ?_) (Set.iUnion₂_subset fun p hp => ?_)
    · obtain ⟨M₀, hM₀, hq₀⟩ := exists_fg_mem_associatedPrimes (M := M) hq
      have : Module.Finite R ↥M₀ := Module.Finite.iff_fg.mpr hM₀
      obtain ⟨Q, hQ, hQq⟩ := (Set.ext_iff.mp (fibreImage_eq_tensorFinite hR) q).mpr
        (exists_finite_mem_associatedPrimes (S := S) (N := N) hq₀)
      have hcontr : (PrimeSpectrum.comap (algebraMap R S) q).asIdeal ∈
          associatedPrimes R (N ⊗[R] ↥M₀) := comap_mem_associatedPrimes hq₀
      exact Set.mem_biUnion
        (associatedPrimes.subset_of_injective (f := M₀.subtype) (Submodule.injective_subtype _)
          (FlatBaseChange.associatedPrimes_tensorProduct_subset_of_flat hcontr))
        ((Set.mem_image _ _ _).mpr ⟨Q, hQ, hQq⟩)
    · obtain ⟨-, φ, hφ⟩ :=
        (isAssociatedPrime_iff_exists_injective_linearMap p.asIdeal M).mp hp
      exact image_subset_of_injective p φ hφ

end DCAG.AssociatedPrimes.FibreRings

open TensorProduct

