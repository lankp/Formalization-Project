/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/LocallyFree/FiniteProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Preliminaries.CommutativeAlgebra.Support
public import Preliminaries.CommutativeAlgebra.Flat.Localization
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite projective modules

## Main results

* `Module.finite_projective_tfae`: eight equivalent conditions for a module to be finite projective,
  among them being finite locally free.

## References

* [Stacks Project, Tag 00NX](https://stacks.math.columbia.edu/tag/00NX)
-/

@[expose] public section

universe u v

namespace DCAG.LocallyFree.FiniteProjective

open Module PrimeSpectrum

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A ring possessing a maximal ideal is nontrivial. -/
theorem nontrivial_of_isMaximal {J : Ideal R} (hJ : J.IsMaximal) : Nontrivial R := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact absurd (Subsingleton.elim J ⊤) hJ.ne_top
  · exact h

/-- A property of ring elements that holds at some element outside every maximal ideal holds on a
set of elements generating the unit ideal. -/
theorem exists_span_eq_top_of_forall_maximal (P : R → Prop)
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → ∃ g ∉ 𝔪, P g) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ g ∈ s, P g := by
  refine ⟨{g | P g}, ?_, fun _ hg ↦ hg⟩
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨g, hg, hPg⟩ := h 𝔪 h𝔪
  exact hg (hle (Ideal.subset_span hPg))

/-- A set spanning the localization of `M` at the powers of `a` also spans the localization at the
powers of `a * b`. -/
private theorem span_image_mkLinearMap_away_mul (a b : R) (s : Set M)
    (h : Submodule.span (Localization.Away a)
      (LocalizedModule.mkLinearMap (Submonoid.powers a) M '' s) = ⊤) :
    Submodule.span (Localization.Away (a * b))
      (LocalizedModule.mkLinearMap (Submonoid.powers (a * b)) M '' s) = ⊤ := by
  rw [Submodule.span_image_eq_top_iff _ (Submonoid.powers a) _ s] at h
  rw [Submodule.span_image_eq_top_iff _ (Submonoid.powers (a * b)) _ s]
  intro m
  obtain ⟨t, ht⟩ := h m
  obtain ⟨n, hn⟩ := t.2
  have hn' : (a : R) ^ n = (t : R) := hn
  refine ⟨⟨(a * b) ^ n, n, rfl⟩, ?_⟩
  change ((a * b) ^ n : R) • m ∈ _
  rw [mul_pow, mul_comm, mul_smul, hn']
  exact Submodule.smul_mem _ _ ht

/-- A surjection from a free module of rank `r` onto a finite flat module of constant rank `r` is
injective. -/
private theorem injective_of_surjective_of_rankAtStalk_eq {S N : Type*} [CommRing S]
    [AddCommGroup N] [Module S N] [Module.Finite S N] [Module.Flat S N] {r : ℕ}
    (hr : ∀ q : PrimeSpectrum S, rankAtStalk (R := S) N q = r) {Ψ : (Fin r → S) →ₗ[S] N}
    (hΨ : Function.Surjective Ψ) : Function.Injective Ψ := by
  refine injective_of_localized_maximal Ψ fun J hJ ↦ ?_
  set RQ := Localization.AtPrime J
  set φ := LocalizedModule.map J.primeCompl Ψ
  have hfree₁ : Module.Free RQ (LocalizedModule J.primeCompl (Fin r → S)) :=
    Module.free_of_isLocalizedModule J.primeCompl (LocalizedModule.mkLinearMap _ _)
  have : Nontrivial S := nontrivial_of_isMaximal hJ
  have hrk₁ : finrank RQ (LocalizedModule J.primeCompl (Fin r → S)) = r := by
    rw [Module.finrank_of_isLocalizedModule_of_free RQ J.primeCompl
      (LocalizedModule.mkLinearMap J.primeCompl (Fin r → S))]
    simp
  have hfree₂ : Module.Free RQ (LocalizedModule J.primeCompl N) :=
    Module.free_of_flat_of_isLocalRing
  let b₁ := Module.finBasisOfFinrankEq RQ (LocalizedModule J.primeCompl (Fin r → S)) hrk₁
  let b₂ := Module.finBasisOfFinrankEq RQ (LocalizedModule J.primeCompl N) (hr ⟨J, hJ.isPrime⟩)
  let e := b₂.equiv b₁ (Equiv.refl (Fin r))
  have hcomp : Function.Injective (e.toLinearMap ∘ₗ φ) :=
    OrzechProperty.injective_of_surjective_endomorphism _
      (e.surjective.comp (LocalizedModule.map_surjective _ Ψ hΨ))
  exact fun a b hab ↦ hcomp (by simpa using congrArg e hab)

/-- If a localization of `M` has a basis indexed by `ι`, it is generated by the images of elements
`x i` of `M`, `i ∈ ι`. -/
private theorem exists_span_image_mkLinearMap_eq_top {ι : Type*} {S : Submonoid R}
    (b : Module.Basis ι (Localization S) (LocalizedModule S M)) :
    ∃ x : ι → M, Submodule.span (Localization S)
      (LocalizedModule.mkLinearMap S M '' Set.range x) = ⊤ := by
  have hmk (y : LocalizedModule S M) : ∃ (m : M) (t : S), y = LocalizedModule.mk m t :=
    LocalizedModule.induction_on (fun m s ↦ ⟨m, s, rfl⟩) y
  choose num den hnum using hmk
  refine ⟨fun i ↦ num (b i), ?_⟩
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hbi : b i = Localization.mk 1 (den (b i)) •
      LocalizedModule.mkLinearMap S M (num (b i)) := by
    rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
    exact hnum (b i)
  rw [SetLike.mem_coe, hbi]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)

/-- If `x₁, …, x_r` generate `M_h` and the rank of `M` is constant equal to `r` on `D(h)`, then
`M_h` is free over `R_h`. -/
private theorem free_localizedModule_away_of_span_eq_top [Module.Finite R M] [Module.Flat R M]
    {r : ℕ} {h : R} (x : Fin r → M)
    (hspan : Submodule.span (Localization.Away h)
      (LocalizedModule.mkLinearMap (Submonoid.powers h) M '' Set.range x) = ⊤)
    (hrank : ∀ q : PrimeSpectrum R, h ∉ q.asIdeal → rankAtStalk (R := R) M q = r) :
    Module.Free (Localization.Away h) (LocalizedModule.Away h M) := by
  set S := Submonoid.powers h with hS
  set R' := Localization.Away h
  set M' := LocalizedModule.Away h M
  set Ψ : (Fin r → R') →ₗ[R'] M' :=
    Fintype.linearCombination R' (fun i ↦ LocalizedModule.mkLinearMap S M (x i)) with hΨ
  have himg : (LocalizedModule.mkLinearMap S M) '' Set.range x
      = Set.range fun i ↦ LocalizedModule.mkLinearMap S M (x i) := (Set.range_comp _ _).symm
  have hsurj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, hΨ, Fintype.range_linearCombination, ← himg]
    exact hspan
  have hinj : Function.Injective Ψ := by
    refine injective_of_surjective_of_rankAtStalk_eq (fun q ↦ ?_) hsurj
    refine (rankAtStalk_isBaseChange (LocalizedModule.isBaseChange S M) q).trans (hrank _ ?_)
    exact fun hmem ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsLocalization.map_units R' ⟨h, Submonoid.mem_powers h⟩))
  exact Module.Free.of_equiv (LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩)

/-- A finite flat module with locally constant rank is free on a standard open neighbourhood of
every closed point. -/
@[sga "3 VIIB 0.3.7" "special case"]
private theorem exists_free_away_of_isLocallyConstant_rankAtStalk [Module.Finite R M]
    [Module.Flat R M] (hlc : IsLocallyConstant (rankAtStalk (R := R) M)) (𝔪 : Ideal R)
    (h𝔪 : 𝔪.IsMaximal) :
    ∃ g ∉ 𝔪, Module.Free (Localization.Away g) (LocalizedModule.Away g M) := by
  have : 𝔪.IsPrime := h𝔪.isPrime
  set r := finrank (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M) with hr
  obtain ⟨V, ⟨g, hgV⟩, hpV, hVU⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show (⟨𝔪, inferInstance⟩ : PrimeSpectrum R) ∈ {q | rankAtStalk (R := R) M q = r} from hr)
      (hlc.isOpen_fiber r)
  subst hgV
  have : Module.Free (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨x, hx⟩ : ∃ x : Fin r → M, Submodule.span (Localization.AtPrime 𝔪)
      (LocalizedModule.mkLinearMap 𝔪.primeCompl M '' Set.range x) = ⊤ :=
    exists_span_image_mkLinearMap_eq_top (Module.finBasisOfFinrankEq _ _ hr.symm)
  obtain ⟨f, hf, hspan⟩ := Submodule.exists_mem_and_span_image_eq_top 𝔪.primeCompl (Set.range x)
    ((Submodule.span_image_eq_top_iff _ 𝔪.primeCompl
      (LocalizedModule.mkLinearMap 𝔪.primeCompl M) _).1 hx)
  have hgm : g ∉ 𝔪 := hpV
  refine ⟨f * g, fun hmem ↦ ?_, ?_⟩
  · rcases (Ideal.IsPrime.mul_mem_iff_mem_or_mem ‹𝔪.IsPrime›).1 hmem with h | h
    exacts [hf h, hgm h]
  · refine free_localizedModule_away_of_span_eq_top x
      (span_image_mkLinearMap_away_mul f g _ (hspan (LocalizedModule.mkLinearMap _ M)))
      fun q hq ↦ hVU ?_
    simp only [SetLike.mem_coe, mem_basicOpen]
    exact fun hg ↦ hq (q.asIdeal.mul_mem_left f hg)

/-- A finitely presented flat module is free on a standard open neighbourhood of every prime. -/
@[sga "6 I 5.8.3" "(ii) ⇒ (i)", sga "6 III 5.2" "(iii), special case"]
private theorem exists_free_away_of_flat_of_finitePresentation [Module.FinitePresentation R M]
    [Module.Flat R M] (𝔭 : Ideal R) (h𝔭 : 𝔭.IsPrime) :
    ∃ g ∉ 𝔭, Module.Free (Localization.Away g) (LocalizedModule.Away g M) := by
  have := h𝔭
  have : Module.Free (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨g, hg, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl M) (Localization.AtPrime 𝔭)
  exact ⟨g, hg, hfree⟩

/-- A finite module that is free on a standard open around every maximal ideal is finite locally
free. -/
private theorem exists_span_free_finite_of_forall_maximal [Module.Finite R M]
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal →
      ∃ g ∉ 𝔪, Module.Free (Localization.Away g) (LocalizedModule.Away g M)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
      Module.Free (Localization.Away f) (LocalizedModule.Away f M) ∧
        Module.Finite (Localization.Away f) (LocalizedModule.Away f M) := by
  obtain ⟨s, hs, hfree⟩ := exists_span_eq_top_of_forall_maximal _ h
  exact ⟨s, hs, fun g hg ↦ ⟨hfree g hg, inferInstance⟩⟩

/-- A finite locally free module is finitely presented and flat. -/
private theorem finitePresentation_and_flat_of_span_free_finite
    (h : ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
      Module.Free (Localization.Away f) (LocalizedModule.Away f M) ∧
        Module.Finite (Localization.Away f) (LocalizedModule.Away f M)) :
    Module.FinitePresentation R M ∧ Module.Flat R M := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨Module.FinitePresentation.of_localizationSpan s hs fun g ↦ ?_,
    Module.flat_of_localized_span R M s hs fun g ↦ ?_⟩ <;>
  have := (h g g.2).1 <;> have := (h g g.2).2
  · exact Module.finitePresentation_of_projective _ _
  · exact (flat_iff_flat_localization (Submonoid.powers g.1) (Localization.Away g.1) _).2
      inferInstance

/-- **Stacks 00NX.** The following are equivalent for a module `M`:

1. `M` is finitely presented and flat;
2. `M` is finite projective;
3. `M` is a direct summand of a finite free module;
4. `M` is finitely presented and free at every prime;
5. `M` is finitely presented and free at every maximal ideal;
6. `M` is finite and locally free;
7. `M` is finite locally free;
8. `M` is finite and free at every prime, and its rank is locally constant on `Spec R`. -/
@[stacks 00NX,
  ega "III 7.3.4" "(1) => (8)",
  ega "IV 2.1.12" "affine, flat everywhere",
  sga "6 I 1.3.1" "affine case; (i)⇔(iii)",
  sga "6 I 2.15.1" "affine case, (3)⇒(7)",
  sga "6 I 5.8.3" "commutative ring case", ega "III 7.9.1", sga "6 I 6.0" "special case"]
theorem _root_.Module.finite_projective_tfae (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] :
    List.TFAE
      [Module.FinitePresentation R M ∧ Module.Flat R M,
       Module.Finite R M ∧ Module.Projective R M,
       ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M) (g : M →ₗ[R] (Fin n → R)), f ∘ₗ g = LinearMap.id,
       Module.FinitePresentation R M ∧ Module.freeLocus R M = Set.univ,
       Module.FinitePresentation R M ∧ ∀ (𝔪 : Ideal R) (_ : 𝔪.IsMaximal),
         Module.Free (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M),
       Module.Finite R M ∧ ∃ s : Set R, Ideal.span s = ⊤ ∧
         ∀ f ∈ s, Module.Free (Localization.Away f) (LocalizedModule.Away f M),
       ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
         Module.Free (Localization.Away f) (LocalizedModule.Away f M) ∧
           Module.Finite (Localization.Away f) (LocalizedModule.Away f M),
       Module.Finite R M ∧ Module.freeLocus R M = Set.univ ∧
         IsLocallyConstant (Module.rankAtStalk (R := R) M)] := by
  tfae_have 1 → 2 := fun ⟨_, _⟩ ↦ ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩
  tfae_have 2 → 3 := fun ⟨_, _⟩ ↦
    have ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
    ⟨n, f, g, hfg⟩
  tfae_have 3 → 2 := fun ⟨n, f, g, hfg⟩ ↦
    ⟨Module.Finite.of_surjective f fun m ↦ ⟨g m, LinearMap.congr_fun hfg m⟩,
      Module.Projective.of_split g f hfg⟩
  tfae_have 2 → 4 := fun ⟨_, _⟩ ↦
    have := Module.finitePresentation_of_projective R M
    ⟨this, Module.freeLocus_eq_univ_iff.2 inferInstance⟩
  tfae_have 4 → 5 := fun ⟨_, h⟩ ↦ ⟨inferInstance, fun 𝔪 h𝔪 ↦
    Module.mem_freeLocus.1 (Set.eq_univ_iff_forall.1 h ⟨𝔪, h𝔪.isPrime⟩)⟩
  tfae_have 5 → 1 := fun ⟨_, h⟩ ↦
    ⟨inferInstance, (flat_iff_flat_localizedModule_atMaximal M).2 fun 𝔪 h𝔪 ↦
      have := h 𝔪 h𝔪; inferInstance⟩
  tfae_have 1 → 7 := fun ⟨_, _⟩ ↦ exists_span_free_finite_of_forall_maximal fun 𝔪 h𝔪 ↦
    exists_free_away_of_flat_of_finitePresentation 𝔪 h𝔪.isPrime
  tfae_have 7 → 6 := fun ⟨s, hs, h⟩ ↦
    ⟨Module.Finite.of_localizationSpan s hs fun g ↦ (h g g.2).2, s, hs, fun g hg ↦ (h g hg).1⟩
  tfae_have 6 → 7 := fun ⟨_, s, hs, h⟩ ↦ ⟨s, hs, fun g hg ↦ ⟨h g hg, inferInstance⟩⟩
  tfae_have 7 → 1 := finitePresentation_and_flat_of_span_free_finite
  tfae_have 1 → 8 := fun ⟨_, _⟩ ↦
    ⟨inferInstance, Module.freeLocus_eq_univ, Module.isLocallyConstant_rankAtStalk⟩
  tfae_have 8 → 7 := fun ⟨_, hloc, hlc⟩ ↦
    have : Module.Flat R M := (flat_iff_forall_flat_atPrime M).2 fun P hP ↦
      have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
        Module.mem_freeLocus.1 (Set.eq_univ_iff_forall.1 hloc ⟨P, hP⟩)
      inferInstance
    exists_span_free_finite_of_forall_maximal
      (exists_free_away_of_isLocallyConstant_rankAtStalk hlc)
  tfae_finish

end DCAG.LocallyFree.FiniteProjective
