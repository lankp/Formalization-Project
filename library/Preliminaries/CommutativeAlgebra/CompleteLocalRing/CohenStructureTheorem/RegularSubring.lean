/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteLocalRing/CohenStructureTheorem/RegularSubring.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.Data.Finset.Functor
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Finiteness
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.DimensionTheorem
public import Preliminaries.CommutativeAlgebra.KrullDimension.GoingUpGoingDown
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.AdicTopology
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.Topology.Sheaves.Presheaf
import Preliminaries.CommutativeAlgebra.Etale.ModuloPowers

/-!
# Regular subrings of a complete local domain

## Main results

* `IsLocalRing.exists_injective_finite_mvPowerSeries`: a complete Noetherian local domain is finite
  over a power series ring over a field or a Cohen ring, with the same residue field.

## References

* [Stacks Project, Tag 00KQ](https://stacks.math.columbia.edu/tag/00KQ)
* [Stacks Project, Tag 00KW](https://stacks.math.columbia.edu/tag/00KW)
* [Stacks Project, Tag 00OJ](https://stacks.math.columbia.edu/tag/00OJ)
* [Stacks Project, Tag 031D](https://stacks.math.columbia.edu/tag/031D)
* [Stacks Project, Tag 032A](https://stacks.math.columbia.edu/tag/032A)
* [Stacks Project, Tag 032D](https://stacks.math.columbia.edu/tag/032D)
-/

@[expose] public section

universe u

namespace DCAG.CompleteLocalRing.RegularSubring

open IsLocalRing

/-! ### Finiteness and injectivity -/

private theorem restrictScalars_maximalIdeal_pow_le_span_sup {S R : Type*}
    [CommRing S] [CommRing R] [Algebra S R] [IsLocalRing R]
    (hres : Function.Surjective ((residue R).comp (algebraMap S R))) (j : ℕ) (G : Finset R)
    (hG : Submodule.span R ↑G = maximalIdeal R ^ j) :
    (maximalIdeal R ^ j).restrictScalars S ≤
      Submodule.span S (G : Set R) ⊔ (maximalIdeal R ^ (j + 1)).restrictScalars S := by
  classical
  intro z hz
  have hz' : z ∈ Submodule.span R (G : Set R) := by rwa [hG]
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hz'
  choose t ht using
    DCAG.Etale.PrincipalPowerIso.exists_sub_mem_maximalIdeal_of_surjective_residue_comp
      (algebraMap S R) hres
  have key : z = (∑ g ∈ G, (t (c g)) • g)
      + ∑ g ∈ G, (c g - algebraMap S R (t (c g))) * g := by
    rw [← hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have h1 : (t (c g)) • g = algebraMap S R (t (c g)) * g := Algebra.smul_def _ _
    rw [h1, smul_eq_mul]
    ring
  rw [key]
  refine Submodule.add_mem_sup ?_ ?_
  · exact Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (by simpa using hg))
  · refine Submodule.sum_mem _ fun g hg ↦ ?_
    have hgm : g ∈ maximalIdeal R ^ j := by rw [← hG]; exact Submodule.subset_span hg
    have hmem : (c g - algebraMap S R (t (c g))) * g
        ∈ maximalIdeal R * maximalIdeal R ^ j := Ideal.mul_mem_mul (ht (c g)) hgm
    rw [← pow_succ'] at hmem
    exact hmem

/-- Let `R` be a Noetherian local ring and `S → R` surjective onto the residue field. For every `j`
there is a finite `A ⊆ R` with `R = S·A + 𝔪 ^ j`. -/
private theorem exists_finset_top_le_span_sup_restrictScalars_pow {S R : Type*} [CommRing S]
    [CommRing R] [Algebra S R] [IsNoetherianRing R] [IsLocalRing R]
    (hres : Function.Surjective ((residue R).comp (algebraMap S R))) (j : ℕ) :
    ∃ A : Finset R, (⊤ : Submodule S R) ≤
      Submodule.span S (A : Set R) ⊔ (maximalIdeal R ^ j).restrictScalars S := by
  classical
  induction j with
  | zero => exact ⟨∅, by simp⟩
  | succ j ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (maximalIdeal R ^ j) : (maximalIdeal R ^ j).FG)
    refine ⟨A ∪ G, ?_⟩
    have hstep : (maximalIdeal R ^ j).restrictScalars S ≤
        Submodule.span S (G : Set R) ⊔ (maximalIdeal R ^ (j + 1)).restrictScalars S :=
      restrictScalars_maximalIdeal_pow_le_span_sup hres j G hG
    calc (⊤ : Submodule S R)
        ≤ Submodule.span S (A : Set R) ⊔ (maximalIdeal R ^ j).restrictScalars S := hA
      _ ≤ _ := by
        refine sup_le (le_trans (Submodule.span_mono (by simp)) le_sup_left)
          (le_trans hstep (sup_le (le_trans (Submodule.span_mono (by simp)) le_sup_left)
            le_sup_right))

private theorem finite_quotient_maximalIdeal_smul_top {S R : Type*} [CommRing S] [CommRing R]
    [IsLocalRing S] [IsNoetherianRing R] [IsLocalRing R]
    (F : S →+* R) (I : Ideal R) {k : ℕ} (hk : (maximalIdeal R) ^ k ≤ I)
    (hres : Function.Surjective ((residue R).comp F)) [Algebra S R] (halg : (algebraMap S R) = F)
    (hP : (maximalIdeal S) • (⊤ : Submodule S R) = I.restrictScalars S) :
    Module.Finite (S ⧸ maximalIdeal S) (R ⧸ (maximalIdeal S) • (⊤ : Submodule S R)) := by
  classical
  obtain ⟨A, hA⟩ :=
    exists_finset_top_le_span_sup_restrictScalars_pow (S := S) (R := R) (by rwa [halg]) k
  have hAP : (⊤ : Submodule S R) ≤
      Submodule.span S (A : Set R) ⊔ (maximalIdeal S) • (⊤ : Submodule S R) := by
    refine hA.trans (sup_le_sup_left ?_ _)
    rw [hP]
    exact Submodule.restrictScalars_mono S hk
  have hSfin : Module.Finite S (R ⧸ (maximalIdeal S) • (⊤ : Submodule S R)) := by
    set P := (maximalIdeal S) • (⊤ : Submodule S R) with hPdef
    rw [Module.finite_def]
    refine ⟨A.image P.mkQ, ?_⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨r, rfl⟩ := P.mkQ_surjective y
    obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.1 (hAP (Submodule.mem_top (x := r)))
    have hmk : P.mkQ r = P.mkQ a := by rw [← hap]; simp [hp]
    rw [hmk, Finset.coe_image, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem ha
  exact Module.Finite.of_restrictScalars_finite S _ _

/-- Let `S` be a complete local ring, `R` a complete Noetherian local ring, and `S → R` a ring map
that is surjective onto the residue field of `R` and maps `𝔪_S` onto a set of generators of an ideal
of definition. Then `R` is finite over `S`. -/
private theorem finite_of_map_maximalIdeal {S R : Type*} [CommRing S] [CommRing R] [IsLocalRing S]
    [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal S) S] (F : S →+* R)
    (I : Ideal R) (hI : Ideal.map F (maximalIdeal S) = I) {k : ℕ}
    (hk : (maximalIdeal R) ^ k ≤ I) [IsAdicComplete I R]
    (hres : Function.Surjective ((residue R).comp F)) : F.Finite := by
  classical
  let _ : Algebra S R := F.toAlgebra
  have halg : (algebraMap S R) = F := rfl
  have hP : (maximalIdeal S) • (⊤ : Submodule S R) = I.restrictScalars S := by
    rw [Ideal.smul_top_eq_map, halg, hI]
  have hsep : ⨅ n : ℕ, (maximalIdeal S) ^ n • (⊤ : Submodule S R) = ⊥ :=
    haveI : IsHausdorff (maximalIdeal S) R :=
      IsHausdorff.of_map (J := I) (by rw [halg, hI])
    IsHausdorff.iInf_pow_smul this
  have hfin : Module.Finite (S ⧸ maximalIdeal S)
      (R ⧸ (maximalIdeal S) • (⊤ : Submodule S R)) :=
    finite_quotient_maximalIdeal_smul_top F I hk hres halg hP
  exact Module.Finite.of_iInf_pow_smul_top_eq_bot_of_finite_quotient_smul_top
    (maximalIdeal S) hsep hfin

/-- Let `S` be a Noetherian local domain and `R` a domain with `dim S ≤ dim R`. An integral ring map
`S → R` is injective. -/
private theorem injective_of_isIntegral_of_ringKrullDim_le {S R : Type*} [CommRing S] [CommRing R]
    [IsNoetherianRing S] [IsLocalRing S] [IsDomain S] [IsDomain R] (F : S →+* R)
    (hF : F.IsIntegral) (hdim : ringKrullDim S ≤ ringKrullDim R) : Function.Injective F := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let G : S ⧸ RingHom.ker F →+* R := Ideal.Quotient.lift (RingHom.ker F) F fun _ hb ↦ hb
  have hGF : G.comp (Ideal.Quotient.mk (RingHom.ker F)) = F := rfl
  have hG : G.IsIntegral := fun r ↦ by
    obtain ⟨q, hqm, hq⟩ := hF r
    exact ⟨q.map (Ideal.Quotient.mk (RingHom.ker F)), hqm.map _,
      by rwa [Polynomial.eval₂_map, hGF]⟩
  let T : S ⧸ Ideal.span {a} →+* S ⧸ RingHom.ker F :=
    Ideal.Quotient.lift _ (Ideal.Quotient.mk (RingHom.ker F)) fun _ hb ↦
      Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.span_singleton_le_iff_mem _).2 haP hb)
  have hTsurj : Function.Surjective T := fun y ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ z, rfl⟩
  have hlt : ringKrullDim (S ⧸ Ideal.span {a}) < ringKrullDim S :=
    ringKrullDim_quotient_span_singleton_lt (mem_nonZeroDivisors_of_ne_zero ha0)
      (le_maximalIdeal (RingHom.ker_isPrime F).ne_top haP)
  exact absurd (hlt.trans_le
    (hdim.trans ((RingHom.IsIntegral.ringKrullDim_le_and_isClosed_comap G hG).1.trans
    (ringKrullDim_le_of_surjective T hTsurj)))) (lt_irrefl _)

/-! ### The common core of the two cases -/

private theorem exists_injective_finite_mvPowerSeries (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsDomain R] (Λ : Type u) [CommRing Λ]
    [IsNoetherianRing Λ] [IsLocalRing Λ]
    (g : Λ →+* R) (s : Finset Λ) (hs : Ideal.span (s : Set Λ) = maximalIdeal Λ)
    (hgres : Function.Surjective ((residue R).comp g)) (d : ℕ) (x : Fin d → R)
    (hdim : ((s.card + d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R) [IsDomain (MvPowerSeries (Fin d) Λ)]
    [hSac : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) Λ)) (MvPowerSeries (Fin d) Λ)]
    (I : Ideal R) (hIdef : I = Ideal.map g (maximalIdeal Λ) ⊔ Ideal.span (Set.range x)) (k : ℕ)
    (hk : maximalIdeal R ^ k ≤ I) [hIac : IsAdicComplete I R] (hxI : ∀ i, x i ∈ I) :
    ∃ _ : IsRegularLocalRing (MvPowerSeries (Fin d) Λ),
      IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) Λ)) (MvPowerSeries (Fin d) Λ) ∧
      ∃ f : MvPowerSeries (Fin d) Λ →+* R, Function.Injective f ∧ f.Finite ∧
      Function.Surjective ((residue R).comp f) := by
  obtain ⟨F, hFX, hFC⟩ := exists_eval₂Hom I x hxI g
  have hcomp : F.comp (MvPowerSeries.C (σ := Fin d)) = g := RingHom.ext hFC
  have hmap : Ideal.map F (maximalIdeal (MvPowerSeries (Fin d) Λ)) = I := by
    rw [maximalIdeal_mvPowerSeries Λ d, Ideal.map_sup, Ideal.map_map, Ideal.map_span, hcomp,
      hIdef]
    congr 1
    rw [← Set.range_comp]
    exact congrArg _ (congrArg Set.range (funext hFX))
  have hres : Function.Surjective ((residue R).comp F) := by
    intro z
    obtain ⟨c, hc⟩ := hgres z
    exact ⟨MvPowerSeries.C c, by simpa [hFC c] using hc⟩
  have hFin : F.Finite := finite_of_map_maximalIdeal F I hmap hk hres
  have hSR : ringKrullDim (MvPowerSeries (Fin d) Λ) ≤ ringKrullDim R :=
    (ringKrullDim_mvPowerSeries_le Λ d s hs).trans hdim
  have hinj : Function.Injective F :=
    injective_of_isIntegral_of_ringKrullDim_le F hFin.to_isIntegral hSR
  have hRS : ringKrullDim R ≤ ringKrullDim (MvPowerSeries (Fin d) Λ) :=
    (RingHom.IsIntegral.ringKrullDim_le_and_isClosed_comap F hFin.to_isIntegral).1
  have hreg : IsRegularLocalRing (MvPowerSeries (Fin d) Λ) := by
    refine ⟨le_antisymm ?_ (ringKrullDim_le_spanFinrank_maximalIdeal _)⟩
    refine le_trans ?_ (hdim.trans hRS)
    exact_mod_cast spanFinrank_maximalIdeal_mvPowerSeries_le Λ d s hs
  exact ⟨hreg, hSac, F, hinj, hFin, hres⟩

/-- Let `R` and `Λ` be complete Noetherian local domains and `g : Λ → R` a homomorphism that maps
`𝔪_Λ` into `𝔪_R` and is surjective onto the residue field. Let `x₁, …, x_d ∈ 𝔪_R` be such that
`R/(𝔪_Λ R + (x₁, …, x_d))` has dimension zero, and let `𝔪_Λ` be generated by `dim R - d` elements or
fewer. Then `Λ⟦X₁, …, X_d⟧` is regular and complete and has an injective finite homomorphism to `R`
that is surjective onto the residue field ([Stacks, Tag 032D]). -/
private theorem exists_of_ringHom (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] [IsAdicComplete (maximalIdeal R) R] (Λ : Type u) [CommRing Λ]
    [IsNoetherianRing Λ] [IsLocalRing Λ] [IsDomain Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    (g : Λ →+* R) (s : Finset Λ) (hs : Ideal.span (s : Set Λ) = maximalIdeal Λ)
    (hgloc : ∀ y : Λ, y ∈ maximalIdeal Λ → g y ∈ maximalIdeal R)
    (hgres : Function.Surjective ((residue R).comp g)) (d : ℕ) (x : Fin d → R)
    (hx : ∀ i, x i ∈ maximalIdeal R)
    (hdef : Ring.KrullDimLE 0
      (R ⧸ ((maximalIdeal Λ).map g ⊔ Ideal.span (Set.range x))))
    (hdim : ((s.card + d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ _ : IsRegularLocalRing (MvPowerSeries (Fin d) Λ),
      IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) Λ)) (MvPowerSeries (Fin d) Λ) ∧
        ∃ f : MvPowerSeries (Fin d) Λ →+* R,
          Function.Injective f ∧ f.Finite ∧ Function.Surjective ((residue R).comp f) := by
  have : IsDomain (MvPowerSeries (Fin d) Λ) := { }
  have hSac : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) Λ))
      (MvPowerSeries (Fin d) Λ) := MvPowerSeries.isAdicComplete_maximalIdeal_fin Λ d
  set I : Ideal R := (maximalIdeal Λ).map g ⊔ Ideal.span (Set.range x) with hIdef
  have hIle : I ≤ maximalIdeal R := by
    refine sup_le ?_ (Ideal.span_le.2 ?_)
    · exact Ideal.map_le_iff_le_comap.2 fun y hy ↦ hgloc y hy
    · rintro _ ⟨i, rfl⟩
      exact hx i
  obtain ⟨k, hk0, hk⟩ := exists_pow_maximalIdeal_le I hIle hdef
  have hIac : IsAdicComplete I R := isAdicComplete_of_pow_maximalIdeal_le I hIle hk0 hk
  have hxI : ∀ i, x i ∈ I := fun i ↦ Submodule.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  exact exists_injective_finite_mvPowerSeries R Λ g s hs hgres d x hdim I hIdef k hk hxI

/-! ### Systems of parameters -/

/-- The quotient of a local ring by an ideal whose radical is the maximal ideal has Krull
dimension zero: the image of the maximal ideal is the nilradical of the quotient. -/
private theorem krullDimLE_zero_quotient_of_radical_eq {A : Type*} [CommRing A] [IsLocalRing A]
    {I : Ideal A} (h : I.radical = maximalIdeal A) : Ring.KrullDimLE 0 (A ⧸ I) := by
  have := isLocalRing_quotient (ne_top_of_le_ne_top
    (h ▸ (maximalIdeal.isMaximal A).ne_top) Ideal.le_radical)
  have hnil : maximalIdeal (A ⧸ I) ≤ nilradical (A ⧸ I) := fun z hz ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨n, hn⟩ := h ▸ mk_mem_maximalIdeal_iff.1 hz
    exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hn⟩
  have hnt : nilradical (A ⧸ I) ≠ ⊤ := fun htop ↦ by
    obtain ⟨n, hn⟩ : IsNilpotent (1 : A ⧸ I) := mem_nilradical.1 ((Ideal.eq_top_iff_one _).1 htop)
    simp at hn
  have : (nilradical (A ⧸ I)).IsMaximal :=
    le_antisymm (le_maximalIdeal hnt) hnil ▸ maximalIdeal.isMaximal (A ⧸ I)
  exact Ring.KrullDimLE.of_isMaximal_nilradical _

/-- A Noetherian local ring `A` has a system of parameters: at most `dim A` elements of the maximal
ideal whose quotient has Krull dimension zero. -/
private theorem exists_systemOfParameters_aux (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] : ∃ (d : ℕ) (x : Fin d → A), (∀ i, x i ∈ maximalIdeal A) ∧
      Ring.KrullDimLE 0 (A ⧸ Ideal.span (Set.range x)) ∧
      ((d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
  classical
  obtain ⟨D, hD⟩ := DCAG.RegularLocalRing.KernelRegularity.exists_natCast_eq_ringKrullDim A
  obtain ⟨⟨I, hIrad, hIrank⟩, -⟩ := ((IsLocalRing.ringKrullDim_eq_tfae D).out 1 3).1 hD
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian I : I.FG).exists_span_finset_card_eq_spanFinrank
  set e := Finset.equivFinOfCardEq (hcard.trans hIrank) with he
  have hrange : Set.range (fun i : Fin D ↦ ((e.symm i : A))) = (s : Set A) := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp⟩
  have hI : Ideal.span (Set.range (fun i : Fin D ↦ ((e.symm i : A)))) = I := by
    rwa [hrange]
  refine ⟨D, fun i ↦ ((e.symm i : A)), fun i ↦ ?_, ?_, le_of_eq hD.symm⟩
  · rw [← hIrad]
    exact Ideal.le_radical (hI ▸ Ideal.subset_span ⟨i, rfl⟩)
  · rw [hI]
    exact krullDimLE_zero_quotient_of_radical_eq hIrad

/-- A complete local domain whose maximal ideal is generated by one nonzero element is a discrete
valuation ring. -/
private theorem isDiscreteValuationRing_of_maximalIdeal_eq_span {A : Type*} [CommRing A]
    [IsDomain A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] {p : A} (hp0 : p ≠ 0)
    (hp : maximalIdeal A = Ideal.span {p}) : IsDiscreteValuationRing A := by
  classical
  have hirr : Irreducible p :=
    ((Ideal.span_singleton_prime hp0).1
      (hp ▸ (inferInstance : (maximalIdeal A).IsPrime))).irreducible
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, hirr, ?_⟩
  intro x hx
  have hex : ∃ n : ℕ, ¬ (p ^ n ∣ x) := by
    by_contra hall
    push Not at hall
    refine hx (IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal A) A) x fun n ↦ ?_)
    rw [SModEq.zero]
    have h1 : x ∈ Ideal.span {p ^ n} := Ideal.mem_span_singleton.2 (hall n)
    simpa [hp, Ideal.span_singleton_pow] using h1
  obtain ⟨k, hk, hkmin⟩ : ∃ k : ℕ, ¬ p ^ k ∣ x ∧ ∀ j < k, p ^ j ∣ x :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ not_not.1 (Nat.find_min hex hj)⟩
  have hkpos : k ≠ 0 := fun hzero ↦ hk (by simp [hzero])
  obtain ⟨u, hu⟩ : p ^ (k - 1) ∣ x := hkmin _ (by lia)
  have hpu : ¬ p ∣ u := by
    rintro ⟨v, rfl⟩
    refine hk ⟨v, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by lia⟩
    rw [Nat.add_sub_cancel] at hu
    rw [hu, pow_succ]
    ring
  have hunit : IsUnit u := by
    by_contra hnu
    exact hpu (Ideal.mem_span_singleton.1
      (hp ▸ (mem_maximalIdeal u).2 (mem_nonunits_iff.2 hnu)))
  exact ⟨k - 1, hunit.unit, by rw [hunit.unit_spec, hu]⟩

/-! ### Producing the coefficient ring -/

private theorem exists_coefficientRing_of_injective (R : Type u) [CommRing R] [IsLocalRing R]
    [IsDomain R] (Λ : LocalSubring R) [IsLocalRing ↥Λ.toSubring]
    [IsAdicComplete (maximalIdeal ↥Λ.toSubring) ↥Λ.toSubring] (g : Λ.toSubring →+* R)
    (hginj : Function.Injective g) (hgloc : ∀ y : Λ.toSubring, y ∈ maximalIdeal Λ.toSubring →
    g y ∈ maximalIdeal R)
    (hmax : maximalIdeal Λ.toSubring = Ideal.span {((ringChar (ResidueField R) : ℕ) : Λ.toSubring)})
    (hgres : Function.Surjective ((residue R).comp g)) :
    ∃ (Λ : Type u) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsNoetherianRing Λ) (_ : IsLocalRing Λ)
      (_ : IsAdicComplete (maximalIdeal Λ) Λ), (IsField Λ ∨ IsCohenRing Λ) ∧
      (maximalIdeal Λ = ⊥ ∨ ∃ p : Λ, p ≠ 0 ∧ maximalIdeal Λ = Ideal.span {p}) ∧ ∃ g : Λ →+* R,
      Function.Injective g ∧ (∀ y : Λ, y ∈ maximalIdeal Λ → g y ∈ maximalIdeal R) ∧
      Function.Surjective ((residue R).comp g) := by
  by_cases hz : ((ringChar (ResidueField R) : ℕ) : Λ.toSubring) = 0
  · have hbot : maximalIdeal Λ.toSubring = ⊥ := by rw [hmax, hz]; simp
    have hfield : IsField Λ.toSubring := isField_iff_maximalIdeal_eq.2 hbot
    have _ : IsNoetherianRing Λ.toSubring := by
      let _ := hfield.toField
      infer_instance
    exact ⟨Λ.toSubring, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Or.inl hfield, Or.inl hbot, g, hginj, hgloc, hgres⟩
  · have hprime : (ringChar (ResidueField R)).Prime := by
      rcases CharP.char_is_prime_or_zero (ResidueField R) (ringChar (ResidueField R)) with h | h
      · exact h
      · exact absurd (by rw [h]; simp) hz
    have hdvr : IsDiscreteValuationRing Λ.toSubring :=
      isDiscreteValuationRing_of_maximalIdeal_eq_span hz hmax
    have : IsCohenRing Λ.toSubring := IsCohenRing.mk ⟨_, hprime, hmax⟩
    exact ⟨Λ.toSubring, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Or.inr inferInstance, Or.inr ⟨_, hz, hmax⟩, g, hginj, hgloc, hgres⟩

/-- A complete local domain `R` has a coefficient ring that is a field or a Cohen ring, and so a
complete local domain whose maximal ideal is zero or generated by one nonzero element. -/
private theorem exists_coefficientRing (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] :
    ∃ (Λ : Type u) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsNoetherianRing Λ) (_ : IsLocalRing Λ)
      (_ : IsAdicComplete (maximalIdeal Λ) Λ),
      (IsField Λ ∨ IsCohenRing Λ) ∧
        (maximalIdeal Λ = ⊥ ∨ ∃ p : Λ, p ≠ 0 ∧ maximalIdeal Λ = Ideal.span {p}) ∧
        ∃ g : Λ →+* R, Function.Injective g ∧
          (∀ y : Λ, y ∈ maximalIdeal Λ → g y ∈ maximalIdeal R) ∧
          Function.Surjective ((residue R).comp g) := by
  obtain ⟨Λ, hcoeff⟩ :=
    (IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries R).1
  have : IsLocalRing Λ.toSubring := Λ.isLocalRing
  have := hcoeff.isLocalHom
  have := hcoeff.isAdicComplete
  set g : Λ.toSubring →+* R := Λ.toSubring.subtype with hg
  have hginj : Function.Injective g := Subtype.val_injective
  have hmcomap : maximalIdeal Λ.toSubring = (maximalIdeal R).comap g :=
    (maximalIdeal_comap g).symm
  have hgloc : ∀ y : Λ.toSubring, y ∈ maximalIdeal Λ.toSubring → g y ∈ maximalIdeal R := by
    intro y hy
    rw [hmcomap] at hy
    exact hy
  have hmax : maximalIdeal Λ.toSubring
      = Ideal.span {((ringChar (ResidueField R) : ℕ) : Λ.toSubring)} := by
    rw [hmcomap, hcoeff.comap_maximalIdeal_eq_span_ringChar]
  have hgres : Function.Surjective ((residue R).comp g) := by
    intro z
    obtain ⟨w, hw⟩ := hcoeff.residueField_map_surjective z
    obtain ⟨b, rfl⟩ := residue_surjective w
    refine ⟨b, ?_⟩
    have hgb : ((residue R).comp g) b = residue R (b : R) := rfl
    rw [hgb]
    simpa [ResidueField.map_residue g b] using hw
  exact exists_coefficientRing_of_injective R Λ g hginj hgloc hmax hgres

private theorem exists_systemOfParameters_of_mem_nonZeroDivisors (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]
    (g : Λ →+* R) (p : Λ) (hpspan : maximalIdeal Λ = Ideal.span {p}) (hqm : g p ∈ maximalIdeal R)
    (hqnzd : g p ∈ nonZeroDivisors R) :
    ∃ (s : Finset Λ) (d : ℕ) (x : Fin d → R), Ideal.span (s : Set Λ) = maximalIdeal Λ ∧
      (∀ i, x i ∈ maximalIdeal R) ∧
      Ring.KrullDimLE 0 (R ⧸ ((maximalIdeal Λ).map g ⊔ Ideal.span (Set.range x))) ∧
      ((s.card + d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
  have hmapq : Ideal.map g (maximalIdeal Λ) = Ideal.span {g p} := by
    rw [hpspan, Ideal.map_span]
    simp
  have : IsLocalRing (R ⧸ Ideal.span {g p}) := isLocalRing_quotient
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 hqm))
  obtain ⟨d, y, hy, hdefy, hdimy⟩ := exists_systemOfParameters_aux (R ⧸ Ideal.span {g p})
  have hlift : ∀ i, ∃ a : R, Ideal.Quotient.mk (Ideal.span {g p}) a = y i :=
    fun i ↦ Ideal.Quotient.mk_surjective (y i)
  choose x hx using hlift
  have hmapx : Ideal.map (Ideal.Quotient.mk (Ideal.span {g p})) (Ideal.span (Set.range x))
      = Ideal.span (Set.range y) := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg _ (congrArg Set.range (funext hx))
  refine ⟨{p}, d, x, by rw [hpspan]; simp, fun i ↦ ?_, ?_, ?_⟩
  · exact mk_mem_maximalIdeal_iff.1 (hx i ▸ hy i)
  · have h1 : ringKrullDim (R ⧸ (Ideal.span {g p} ⊔ Ideal.span (Set.range x)))
        = ringKrullDim ((R ⧸ Ideal.span {g p}) ⧸ Ideal.span (Set.range y)) := by
      rw [← hmapx]
      exact (ringKrullDim_eq_of_ringEquiv
        (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {g p}) (Ideal.span (Set.range x)))).symm
    rw [hmapq, Ring.krullDimLE_iff, h1]
    exact Ring.krullDimLE_iff.1 hdefy
  · have h3 : ringKrullDim (R ⧸ Ideal.span {g p}) + 1 = ringKrullDim R :=
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        hqnzd hqm
    calc ((({p} : Finset Λ).card + d : ℕ) : WithBot ℕ∞) = (d : WithBot ℕ∞) + 1 := by
          rw [Finset.card_singleton, Nat.cast_add, Nat.cast_one, add_comm]
      _ ≤ ringKrullDim (R ⧸ Ideal.span {g p}) + 1 := by gcongr
      _ = ringKrullDim R := h3

/-- Let `Λ → R` be a coefficient ring whose maximal ideal is zero or generated by one nonzero
element. Then `R/𝔪_Λ R` has a system of parameters with `d` elements, and `𝔪_Λ` has a set `s` of
generators with `#s + d ≤ dim R`. -/
private theorem exists_systemOfParameters (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsDomain R] (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]
    (g : Λ →+* R) (hginj : Function.Injective g)
    (hgloc : ∀ y : Λ, y ∈ maximalIdeal Λ → g y ∈ maximalIdeal R)
    (hm : maximalIdeal Λ = ⊥ ∨ ∃ p : Λ, p ≠ 0 ∧ maximalIdeal Λ = Ideal.span {p}) :
    ∃ (s : Finset Λ) (d : ℕ) (x : Fin d → R), Ideal.span (s : Set Λ) = maximalIdeal Λ ∧
      (∀ i, x i ∈ maximalIdeal R) ∧
      Ring.KrullDimLE 0 (R ⧸ ((maximalIdeal Λ).map g ⊔ Ideal.span (Set.range x))) ∧
      ((s.card + d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
  rcases hm with hbot | ⟨p, hp0, hpspan⟩
  · obtain ⟨d, x, hx, hdef, hdim⟩ := exists_systemOfParameters_aux R
    refine ⟨∅, d, x, by simp [hbot], hx, ?_, by simpa using hdim⟩
    rwa [hbot, Ideal.map_bot, bot_sup_eq]
  · have hq0 : g p ≠ 0 := fun h ↦ hp0 (hginj (by rw [h, map_zero]))
    have hqm : g p ∈ maximalIdeal R :=
      hgloc p (hpspan ▸ Ideal.mem_span_singleton_self p)
    have hqnzd : g p ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hq0
    exact exists_systemOfParameters_of_mem_nonZeroDivisors R Λ g p hpspan hqm hqnzd

end DCAG.CompleteLocalRing.RegularSubring

open IsLocalRing
open DCAG.CompleteLocalRing.RegularSubring

/-- Let `R` be a complete Noetherian local domain. Then there are a field or Cohen ring `Λ` and an
injective finite ring map `Λ[[X_1, …, X_d]] → R` that is surjective onto the residue field. The ring
`Λ[[X_1, …, X_d]]` is regular and complete. -/
@[stacks 032D, ega "0 19.8.8"
    "(ii)"]
theorem IsLocalRing.exists_injective_finite_mvPowerSeries (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R] :
    ∃ (d : ℕ) (Λ : Type u) (_ : CommRing Λ) (_ : IsDomain Λ),
      (IsField Λ ∨ IsCohenRing Λ) ∧
        ∃ _ : IsRegularLocalRing (MvPowerSeries (Fin d) Λ),
          IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) Λ)) (MvPowerSeries (Fin d) Λ) ∧
            ∃ f : MvPowerSeries (Fin d) Λ →+* R,
              Function.Injective f ∧ f.Finite ∧ Function.Surjective ((residue R).comp f) := by
  obtain ⟨Λ, _, _, _, _, _, hcase, hm, g, hginj, hgloc, hgres⟩ := exists_coefficientRing R
  obtain ⟨s, d, x, hs, hx, hdef, hdim⟩ :=
    exists_systemOfParameters R Λ g hginj hgloc hm
  obtain ⟨hSreg, hSac, f, hinj, hfin, hfres⟩ :=
    exists_of_ringHom R Λ g s hs hgloc hgres d x hx hdef hdim
  exact ⟨d, Λ, inferInstance, inferInstance, hcase, hSreg, hSac, f, hinj, hfin, hfres⟩
