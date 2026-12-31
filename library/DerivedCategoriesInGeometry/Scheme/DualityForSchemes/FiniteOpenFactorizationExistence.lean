/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizingModule0BVG.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.RingHom.FiniteType
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule

/-!
# Existence of finite-open factorizations

A `DCAG.Discriminant.FiniteOpenFactorization A B` is a factorization `A → B' → B` with `A → B'`
finite and `Spec B → Spec B'` an open immersion. By Zariski's main theorem a quasi-finite algebra of
finite type has one.

## Main results

* `DCAG.Discriminant.isOpenEmbedding_comap_of_awayCover`,
  `DCAG.Discriminant.awayMap_bijective_of_awayCover`: a ring map `R → B` that becomes an isomorphism
  after inverting elements `rᵢ` of `R` whose images generate the unit ideal of `B` is an open
  immersion on spectra.
* `DCAG.Discriminant.exists_finiteOpenFactorization`: the existence.

## References

* [Stacks Project, Tag 0BVG](https://stacks.math.columbia.edu/tag/0BVG)
* [Stacks Project, Tag 0BSZ](https://stacks.math.columbia.edu/tag/0BSZ)
-/

@[expose] public section

open Topology

universe u

namespace DCAG.Discriminant

section AwayCover

variable {R B : Type*} [CommRing R] [CommRing B] {φ : R →+* B}
  {ι : Type*} {ρ : ι → R}

/-- If the elements `φ (ρ i)` generate the unit ideal of `B`, no prime of `B` contains all of them.
-/
theorem exists_notMem_of_span_eq_top
    (hspan : Ideal.span (Set.range fun i ↦ φ (ρ i)) = ⊤) (p : PrimeSpectrum B) :
    ∃ i, φ (ρ i) ∉ p.asIdeal := by
  by_contra h
  push Not at h
  refine p.isPrime.ne_top (top_le_iff.1 ?_)
  rw [← hspan, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact h i

variable (φ) in
/-- The map `Localization.awayMap φ r` and `φ` commute with the maps to the localizations at `r` and
`φ r`. -/
theorem awayMap_comp_algebraMap (r : R) :
    (Localization.awayMap φ r).comp (algebraMap R (Localization.Away r)) =
      (algebraMap B (Localization.Away (φ r))).comp φ :=
  IsLocalization.map_comp _

variable (φ) in
/-- The map `Spec B[1/φ r] → Spec R` factors through `Spec B` and through `Spec R[1/r]`. -/
theorem comap_comp_eq_of_away (r : R) :
    PrimeSpectrum.comap (algebraMap R (Localization.Away r)) ∘
        PrimeSpectrum.comap (Localization.awayMap φ r) =
      PrimeSpectrum.comap φ ∘
        PrimeSpectrum.comap (algebraMap B (Localization.Away (φ r))) := by
  rw [← PrimeSpectrum.comap_comp, ← PrimeSpectrum.comap_comp, awayMap_comp_algebraMap]

/-- If the `D(φ rᵢ)` cover `Spec B` and `φ` becomes an isomorphism after inverting each `rᵢ`, the
image of `Spec B` in `Spec R` is the union of the `D(rᵢ)`. -/
theorem range_comap_eq_iUnion_basicOpen_of_awayCover
    (hspan : Ideal.span (Set.range fun i ↦ φ (ρ i)) = ⊤)
    (hbij : ∀ i, Function.Bijective (Localization.awayMap φ (ρ i))) :
    Set.range (PrimeSpectrum.comap φ) =
      ⋃ i, (PrimeSpectrum.basicOpen (ρ i) : Set (PrimeSpectrum R)) := by
  apply Set.Subset.antisymm
  · rintro q ⟨p, rfl⟩
    obtain ⟨i, hi⟩ := exists_notMem_of_span_eq_top hspan p
    exact Set.mem_iUnion.2 ⟨i, (PrimeSpectrum.mem_basicOpen _ _).2 hi⟩
  · intro q hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (ρ i)) (ρ i)] at hi
    obtain ⟨x, hx⟩ := hi
    obtain ⟨y, hy⟩ := (PrimeSpectrum.isHomeomorph_comap_of_bijective (hbij i)).bijective.2 x
    refine ⟨PrimeSpectrum.comap (algebraMap B (Localization.Away (φ (ρ i)))) y, ?_⟩
    have hsq := congrFun (comap_comp_eq_of_away φ (ρ i)) y
    simp only [Function.comp_apply] at hsq
    rw [← hsq, hy, hx]

/-- A prime of `B` that does not contain `b` comes from `B[1/b]`. -/
private theorem mem_range_comap_algebraMap_away {b : B} {p : PrimeSpectrum B}
    (hp : b ∉ p.asIdeal) :
    p ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away b))) := by
  rw [PrimeSpectrum.localization_away_comap_range _ b]
  exact (PrimeSpectrum.mem_basicOpen _ _).2 hp

/-- If `φ` becomes an isomorphism after inverting `r`, then `Spec B[1/φ r] → Spec R` is an open
embedding. -/
private theorem isOpenEmbedding_comap_comp_comap_away {r : R}
    (hbij : Function.Bijective (Localization.awayMap φ r)) :
    IsOpenEmbedding (PrimeSpectrum.comap φ ∘
      PrimeSpectrum.comap (algebraMap B (Localization.Away (φ r)))) := by
  rw [← comap_comp_eq_of_away φ r]
  exact (PrimeSpectrum.localization_away_isOpenEmbedding _ r).comp
    (PrimeSpectrum.isHomeomorph_comap_of_bijective hbij).isOpenEmbedding

/-- If the `D(φ rᵢ)` cover `Spec B` and `φ` becomes an isomorphism after inverting each `rᵢ`, then
`Spec B → Spec R` is injective. -/
private theorem injective_comap_of_awayCover
    (hspan : Ideal.span (Set.range fun i ↦ φ (ρ i)) = ⊤)
    (hbij : ∀ i, Function.Bijective (Localization.awayMap φ (ρ i))) :
    Function.Injective (PrimeSpectrum.comap φ) := by
  intro p₁ p₂ h
  obtain ⟨i, hi⟩ := exists_notMem_of_span_eq_top hspan p₁
  have hi₂ : φ (ρ i) ∉ p₂.asIdeal := by
    intro hmem₂
    refine hi ?_
    have h₂ : ρ i ∈ (PrimeSpectrum.comap φ p₂).asIdeal := hmem₂
    rw [← h] at h₂
    exact h₂
  obtain ⟨q₁, hq₁⟩ := mem_range_comap_algebraMap_away hi
  obtain ⟨q₂, hq₂⟩ := mem_range_comap_algebraMap_away hi₂
  have hq : q₁ = q₂ :=
    (isOpenEmbedding_comap_comp_comap_away (hbij i)).injective
      (by simpa only [Function.comp_apply, hq₁, hq₂] using h)
  rw [← hq₁, ← hq₂, hq]

/-- If the `D(φ rᵢ)` cover `Spec B` and `φ` becomes an isomorphism after inverting each `rᵢ`, then
`Spec B → Spec R` is an open embedding. -/
theorem isOpenEmbedding_comap_of_awayCover
    (hspan : Ideal.span (Set.range fun i ↦ φ (ρ i)) = ⊤)
    (hbij : ∀ i, Function.Bijective (Localization.awayMap φ (ρ i))) :
    IsOpenEmbedding (PrimeSpectrum.comap φ) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (PrimeSpectrum.continuous_comap φ)
    (injective_comap_of_awayCover hspan hbij) ?_
  intro W hW
  have hcover : PrimeSpectrum.comap φ '' W =
      ⋃ i, (PrimeSpectrum.comap φ ∘
        PrimeSpectrum.comap (algebraMap B (Localization.Away (φ (ρ i))))) ''
          (PrimeSpectrum.comap (algebraMap B (Localization.Away (φ (ρ i)))) ⁻¹' W) := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i ↦ ?_)
    · rintro y ⟨p, hpW, rfl⟩
      obtain ⟨i, hi⟩ := exists_notMem_of_span_eq_top hspan p
      obtain ⟨q, hq⟩ := mem_range_comap_algebraMap_away hi
      refine Set.mem_iUnion.2 ⟨i, q, ?_, ?_⟩
      · rwa [Set.mem_preimage, hq]
      · simp only [Function.comp_apply, hq]
    · rintro y ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
  rw [hcover]
  exact isOpen_iUnion fun i ↦ (isOpenEmbedding_comap_comp_comap_away (hbij i)).isOpenMap _
    (hW.preimage (PrimeSpectrum.continuous_comap _))

/-- If `D(g)` lies in the image of `Spec B`, then `g` lies in the radical of the ideal generated by
the `rᵢ`. -/
theorem mem_radical_span_of_basicOpen_subset_range
    (hspan : Ideal.span (Set.range fun i ↦ φ (ρ i)) = ⊤)
    (hbij : ∀ i, Function.Bijective (Localization.awayMap φ (ρ i)))
    {g : R}
    (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆
      Set.range (PrimeSpectrum.comap φ)) :
    g ∈ (Ideal.span (Set.range ρ)).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro J ⟨hJle, hJp⟩
  by_contra hgJ
  have hJmem : (⟨J, hJp⟩ : PrimeSpectrum R) ∈
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) :=
    (PrimeSpectrum.mem_basicOpen _ _).2 hgJ
  have hrange := hg hJmem
  rw [range_comap_eq_iUnion_basicOpen_of_awayCover hspan hbij] at hrange
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hrange
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hi (hJle (Ideal.subset_span ⟨i, rfl⟩))

/-- The away localization map of an injective ring map is injective. -/
private theorem awayMap_injective_of_injective (hinj : Function.Injective φ) (r : R) :
    Function.Injective (Localization.awayMap φ r) := by
  rw [Localization.awayMap_injective_iff]
  intro a ha
  exact ⟨0, by rw [hinj (ha.trans (map_zero φ).symm), mul_zero]⟩

/-- A power of an element of the radical of `(r₁, …, rₙ)` is a combination of the `rᵢ ^ N`. -/
private theorem exists_sum_mul_pow_eq_pow [Fintype ι] {g : R}
    (hg : g ∈ (Ideal.span (Set.range ρ)).radical) (N : ℕ) :
    ∃ (k : ℕ) (c : ι → R), ∑ i, c i * ρ i ^ N = g ^ k := by
  have hle : Ideal.span (Set.range ρ) ≤ (Ideal.span (Set.range fun i ↦ ρ i ^ N)).radical := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    exact ⟨N, Ideal.subset_span ⟨i, rfl⟩⟩
  obtain ⟨k, hk⟩ := (Ideal.radical_mono hle).trans_eq (Ideal.radical_idem _) hg
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hk
  exact ⟨k, c, by simpa [smul_eq_mul] using hc⟩

/-- If `D(g)` lies in the image of `Spec B`, then `φ` becomes an isomorphism after inverting `g`. -/
theorem awayMap_bijective_of_awayCover [Finite ι]
    (hinj : Function.Injective φ)
    (hspan : Ideal.span (Set.range fun i ↦ φ (ρ i)) = ⊤)
    (hbij : ∀ i, Function.Bijective (Localization.awayMap φ (ρ i)))
    (g : R)
    (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆
      Set.range (PrimeSpectrum.comap φ)) :
    Function.Bijective (Localization.awayMap φ g) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨awayMap_injective_of_injective hinj g, ?_⟩
  rw [Localization.awayMap_surjective_iff]
  intro a
  choose b m hbm using fun i ↦ Localization.awayMap_surjective_iff.1 (hbij i).2 a
  set N := Finset.univ.sup m
  have hmN : ∀ i, m i ≤ N := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  have hs : ∀ i, φ (ρ i ^ (N - m i) * b i) = φ (ρ i) ^ N * a := by
    intro i
    rw [map_mul, map_pow, hbm i, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hmN i)]
  obtain ⟨k, c, hsum⟩ :=
    exists_sum_mul_pow_eq_pow (mem_radical_span_of_basicOpen_subset_range hspan hbij hg) N
  refine ⟨∑ i, c i * (ρ i ^ (N - m i) * b i), k, ?_⟩
  calc φ (∑ i, c i * (ρ i ^ (N - m i) * b i))
      = ∑ i, φ (c i) * (φ (ρ i) ^ N * a) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hs i]
    _ = (∑ i, φ (c i) * φ (ρ i) ^ N) * a := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = φ (∑ i, c i * ρ i ^ N) * a := by
        rw [map_sum]
        refine congrArg (· * a) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [map_mul, map_pow]
    _ = φ g ^ k * a := by rw [hsum, map_pow]

end AwayCover

section Assemble

/-- Finitely many `A`-subalgebras of `B`, finite over `A`, lie in a subalgebra finite over `A`. -/
private theorem exists_finite_subalgebra_le {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type*} [Finite ι] (S : ι → Subalgebra A B) (hfg : ∀ i, (S i).toSubmodule.FG) :
    ∃ M : Subalgebra A B, Module.Finite A M ∧ ∀ i, S i ≤ M := by
  choose G hG using fun i ↦ hfg i
  have hintegral : ∀ i, ∀ x ∈ (G i : Set B), IsIntegral A x := by
    intro i x hx
    have hxS : x ∈ Subalgebra.toSubmodule (S i) := by
      rw [← hG i]
      exact Submodule.subset_span hx
    exact IsIntegral.of_mem_of_fg (S i) (hfg i) x hxS
  set C : Set B := ⋃ i, (G i : Set B)
  have hCfin : C.Finite := Set.finite_iUnion fun i ↦ (G i).finite_toSet
  have hCint : ∀ x ∈ C, IsIntegral A x := fun x hx ↦
    (Set.mem_iUnion.1 hx).elim fun i hi ↦ hintegral i x hi
  set M : Subalgebra A B := Algebra.adjoin A C
  refine ⟨M, Algebra.finite_adjoin_of_finite_of_isIntegral hCfin hCint, fun i x hx ↦ ?_⟩
  have hx' : x ∈ Submodule.span A (G i : Set B) := by
    rw [hG i]
    simpa using hx
  have hxM : x ∈ Subalgebra.toSubmodule M := by
    refine Submodule.span_le.2 (fun y hy ↦ ?_) hx'
    exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, hy⟩)
  simpa using hxM

/-- Let `Sᵢ ⊆ B` be finitely many `A`-subalgebras, finite over `A`, and `rᵢ ∈ Sᵢ` elements that
generate the unit ideal of `B`, such that every element of `B` is brought into `Sᵢ` by a power of
`rᵢ`. Then `B` has a finite-open factorization over `A`. -/
theorem exists_finiteOpenFactorization_of_awayCover
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type*} [Finite ι] (S : ι → Subalgebra A B) (ρ : ι → B)
    (hfg : ∀ i, (S i).toSubmodule.FG)
    (hmem : ∀ i, ρ i ∈ S i)
    (hdom : ∀ (i : ι) (a : B), ∃ m : ℕ, ρ i ^ m * a ∈ S i)
    (hspan : Ideal.span (Set.range ρ) = ⊤) :
    Nonempty (FiniteOpenFactorization.{u, u, u} A B) := by
  obtain ⟨M, hfinM, hSle⟩ := exists_finite_subalgebra_le S hfg
  set φ : (↥M) →+* B := algebraMap (↥M) B
  have hinj : Function.Injective φ := Subtype.val_injective
  set ρ' : ι → ↥M := fun i ↦ ⟨ρ i, hSle i (hmem i)⟩
  have hφρ : ∀ i, φ (ρ' i) = ρ i := fun _ ↦ rfl
  have hspan' : Ideal.span (Set.range fun i ↦ φ (ρ' i)) = ⊤ := by
    simpa only [hφρ] using hspan
  have hbij' : ∀ i, Function.Bijective (Localization.awayMap φ (ρ' i)) := by
    intro i
    refine ⟨awayMap_injective_of_injective hinj _, ?_⟩
    rw [Localization.awayMap_surjective_iff]
    intro a
    obtain ⟨m, hm⟩ := hdom i a
    exact ⟨⟨ρ i ^ m * a, hSle i hm⟩, m, rfl⟩
  exact ⟨{ middle := ↥M
           commRingMiddle := inferInstance
           algebraMiddle := inferInstance
           algebraTarget := inferInstance
           scalarTower := inferInstance
           finite_middle := hfinM
           isOpenEmbedding_comap := isOpenEmbedding_comap_of_awayCover hspan' hbij'
           awayMap_bijective := fun g hg ↦
             awayMap_bijective_of_awayCover hinj hspan' hbij' g hg }⟩

end Assemble

section ZariskiMainTheorem

/-- At every prime `p` of a quasi-finite algebra `B` of finite type over `A` there are a finite
subalgebra `S'` and an element `r` of `S'` outside `p` with `S'[1/r] = B[1/r]`. -/
private theorem exists_fg_subalgebra_and_notMem {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] [Algebra.QuasiFinite A B] (p : PrimeSpectrum B) :
    ∃ S' : Subalgebra A B, (Subalgebra.toSubmodule S').FG ∧
      ∃ r : B, r ∈ S' ∧ r ∉ p.asIdeal ∧ ∀ a : B, ∃ m : ℕ, r ^ m * a ∈ S' := by
  obtain ⟨S', hfg, r, hrp, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := A) p.asIdeal
  refine ⟨S', hfg, r.1, r.2, hrp, fun a ↦ ?_⟩
  obtain ⟨x, m, hx⟩ := Localization.awayMap_surjective_iff.1 hbij.2 a
  have hx' : (r : B) ^ m * a = (x : B) := by simpa using hx.symm
  exact ⟨m, hx' ▸ x.2⟩

/-- Zariski's main theorem: a quasi-finite algebra of finite type has a finite-open factorization.
-/
theorem exists_finiteOpenFactorization {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] [Algebra.QuasiFinite A B] :
    Nonempty (FiniteOpenFactorization.{u, u, u} A B) := by
  classical
  choose S hfg ρ₀ hmem hnotmem hdom using exists_fg_subalgebra_and_notMem (A := A) (B := B)
  have hspan : Ideal.span (Set.range ρ₀) = ⊤ := by
    by_contra hne
    obtain ⟨q, hq, hqle⟩ := Ideal.exists_le_maximal _ hne
    exact hnotmem ⟨q, hq.isPrime⟩ (hqle (Ideal.subset_span ⟨⟨q, hq.isPrime⟩, rfl⟩))
  obtain ⟨T, hTsub, hT1⟩ :=
    Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hspan)
  choose π hπ using fun x : {y : B // y ∈ T} ↦ hTsub x.2
  refine exists_finiteOpenFactorization_of_awayCover
    (ι := {y : B // y ∈ T}) (fun i ↦ S (π i)) (fun i ↦ i.1)
    (fun i ↦ hfg (π i)) (fun i ↦ ?_) (fun i a ↦ ?_) ?_
  · rw [← hπ i]
    exact hmem (π i)
  · rw [← hπ i]
    exact hdom (π i) a
  · refine (Ideal.eq_top_iff_one _).2 ?_
    have hr : (Set.range fun i : {y : B // y ∈ T} ↦ (i.1 : B)) = (T : Set B) :=
      Subtype.range_coe
    rw [hr]
    exact hT1

end ZariskiMainTheorem

end DCAG.Discriminant
