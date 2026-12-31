/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Regular/SingularLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.GenericFinitePresentation
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.Locus
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.Noetherian
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.LocalCriterion
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.RelativeConormal
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.PurelyInseparable.BaseChange
public import Preliminaries.CommutativeAlgebra.RegularRing.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus
public import Preliminaries.CommutativeAlgebra.Smooth.Field
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.DimensionTwoOpens
public import Preliminaries.CommutativeAlgebra.Support
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.Topology.Noetherian.OpenViaIrreducibleClosed
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The singular locus and the J-conditions

## Main definitions

* `IsJ0`, `IsJ1`, `IsJ2`: the regular locus of `Spec R` contains a nonempty open subset; it is open;
  it is open for every algebra of finite type over `R`

## Main results

* `isJ1_iff_zeroLocus_inter_regularLocus_contains_nonempty_open`: a Noetherian ring is J-1 if and
  only if for each regular prime `p` the regular locus contains a nonempty open subset of `V(p)`
* `isJ1_of_forall_quotient_isJ0`: a Noetherian ring is J-1 if its quotients by primes are J-0
* `isJ0_of_injective_finiteType`: J-0 descends along an injective map of finite type of domains
* `isJ0_of_finiteType_injective_of_isSeparable_fractionRing`: J-0 ascends along such a map if the
  extension of the fraction fields is separable
* `isJ2_tfae`: characterizations of J-2 for Noetherian rings

## Implementation notes

The definitions do not assume that the ring is Noetherian.  In `IsJ2` the algebras are in the
universe of `R`.

## References

* [H. Matsumura, *Commutative Algebra*, (32.B)][MatCA]
* [Stacks Project, Tag 07P6](https://stacks.math.columbia.edu/tag/07P6)
-/

@[expose] public section

universe u v

open Set
open scoped TensorProduct

/-- A ring is J-0 if the regular locus of its spectrum contains a nonempty open subset. -/
@[stacks 07P7 "(1)"]
def IsJ0 (R : Type u) [CommRing R] : Prop :=
  ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧
    U ⊆ {x | IsRegularLocalRing (Localization.AtPrime x.asIdeal)}

/-- A ring is J-1 if the regular locus of its spectrum is open. -/
@[stacks 07P7 "(2)"]
def IsJ1 (R : Type u) [CommRing R] : Prop :=
  IsOpen {x : PrimeSpectrum R | IsRegularLocalRing (Localization.AtPrime x.asIdeal)}

/-- A ring is J-2 if every algebra of finite type over it is J-1. -/
@[stacks 07P7 "(3)"]
def IsJ2 (R : Type u) [CommRing R] : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.FiniteType R S], IsJ1 S

/-! ### Localizations -/

/-- For a localization `B` of `A` and a prime `q` of `B`, the local ring of `A` at `q ∩ A` is
regular if and only if that of `B` at `q` is. -/
private theorem isRegularLocalRing_atPrime_comap_iff {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (q : Ideal B) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap A B))) ↔
      IsRegularLocalRing (Localization.AtPrime q) := by
  have : IsLocalization.AtPrime (Localization.AtPrime q) (q.comap (algebraMap A B)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (T := Localization.AtPrime q) q
  let e := (IsLocalization.algEquiv (q.comap (algebraMap A B)).primeCompl
    (Localization.AtPrime (q.comap (algebraMap A B))) (Localization.AtPrime q)).toRingEquiv
  exact ⟨fun h ↦ have := h; IsRegularLocalRing.of_ringEquiv e,
    fun h ↦ have := h; IsRegularLocalRing.of_ringEquiv e.symm⟩

/-- If the local ring of a Noetherian ring at a prime `q` is regular, then so are those at the
primes contained in `q`. -/
private theorem isRegularLocalRing_atPrime_of_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p q : Ideal R) [p.IsPrime] [q.IsPrime] (hpq : p ≤ q)
    (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have h (P : Ideal R) [P.IsPrime] (hP : P = p) (h : IsRegularLocalRing (Localization.AtPrime P)) :
      IsRegularLocalRing (Localization.AtPrime p) := by
    subst hP
    exact h
  have : IsRegularRing (Localization.AtPrime q) :=
    ((IsLocalRing.isRegularRing_tfae (R := Localization.AtPrime q)).out 1 3).mp hq
  let e := IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime q) q
  let Q := e.symm ⟨p, inferInstance, hpq⟩
  have : Q.1.IsPrime := Q.2
  exact h (Q.1.comap (algebraMap R _)) (congrArg Subtype.val (e.apply_symm_apply _))
    ((isRegularLocalRing_atPrime_comap_iff q.primeCompl Q.1).mpr
      (IsRegularRing.isRegularLocalRing_localization _))

/-- A localization `B` of a Noetherian ring `A` is regular if the local rings of `A` at the primes
of `B` are. -/
private theorem isRegularRing_localization_of_subset_regularLocus
    {A B : Type*} [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B]
    (h : ∀ q : PrimeSpectrum B,
      IsRegularLocalRing (Localization.AtPrime ((q.asIdeal).comap (algebraMap A B)))) :
    IsRegularRing B := by
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  rw [isRegularRing_iff]
  intro q hq
  exact (isRegularLocalRing_atPrime_comap_iff M q).1 (h ⟨q, hq⟩)

/-- A ring is J-0 if a localization at one element is. -/
theorem isJ0_of_isLocalizationAway (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (f : A)
    [IsLocalization.Away f B] (hB : IsJ0 B) :
    IsJ0 A := by
  obtain ⟨U, hU, hUne, hreg⟩ := hB
  let j : PrimeSpectrum B → PrimeSpectrum A :=
    PrimeSpectrum.comap (algebraMap A B)
  have hj : Topology.IsOpenEmbedding j := PrimeSpectrum.localization_away_isOpenEmbedding B f
  refine ⟨j '' U, hj.isOpenMap U hU, hUne.image j, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  exact (isRegularLocalRing_atPrime_comap_iff (Submonoid.powers f) y.asIdeal).2 (hreg hy)

/-- A nontrivial regular ring is J-0. -/
theorem isJ0_of_isRegularRing (A : Type*) [CommRing A] [IsRegularRing A] [Nontrivial A] : IsJ0 A :=
  ⟨Set.univ, isOpen_univ, Set.univ_nonempty,
    fun x _ ↦ IsRegularRing.isRegularLocalRing_localization x.asIdeal⟩

/-- A Noetherian ring which is J-0 has a regular localization at a nonzero element. -/
theorem exists_regular_localizationAway (A : Type*) [CommRing A] [IsNoetherianRing A]
    (hA : IsJ0 A) :
    ∃ f : A, f ≠ 0 ∧ IsRegularRing (Localization.Away f) := by
  obtain ⟨U, hU, ⟨x, hx⟩, hreg⟩ := hA
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx hU
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hxf
  refine ⟨f, hf, ?_⟩
  refine isRegularRing_localization_of_subset_regularLocus (Submonoid.powers f) fun q ↦ ?_
  have hmem : (⟨q.asIdeal.comap (algebraMap A (Localization.Away f)), inferInstance⟩ :
      PrimeSpectrum A) ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact ⟨q, rfl⟩
  exact hreg (hfU hmem)

/-! ### Openness of the regular locus -/

/-- A Noetherian ring is J-1 if and only if for each prime `p` with regular local ring the regular
locus contains a nonempty open subset of `V(p)`. -/
@[stacks 07P8]
theorem isJ1_iff_zeroLocus_inter_regularLocus_contains_nonempty_open (R : Type u) [CommRing R]
    [IsNoetherianRing R] :
    IsJ1 R ↔
      ∀ p : PrimeSpectrum R,
        IsRegularLocalRing (Localization.AtPrime p.asIdeal) →
          ∃ U : Set (PrimeSpectrum R), IsOpen U ∧
            (U ∩ PrimeSpectrum.zeroLocus p.asIdeal).Nonempty ∧
            U ∩ PrimeSpectrum.zeroLocus p.asIdeal ⊆
              PrimeSpectrum.zeroLocus p.asIdeal ∩
                {x | IsRegularLocalRing (Localization.AtPrime x.asIdeal)} := by
  let E : Set (PrimeSpectrum R) :=
    {x | IsRegularLocalRing (Localization.AtPrime x.asIdeal)}
  change IsOpen E ↔ _
  constructor
  · intro hE p hp
    exact ⟨E, hE, ⟨p, hp, (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl⟩,
      fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  · intro h
    rw [Topology.isOpen_iff_inter_irreducible_closed]
    intro Y hYclosed hYirr
    rcases eq_empty_or_nonempty (E ∩ Y) with hEY | hEY
    · exact Or.inl hEY
    · right
      let p : PrimeSpectrum R := ⟨PrimeSpectrum.vanishingIdeal Y,
        PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hYirr⟩
      let : p.asIdeal.IsPrime := p.2
      have hY : Y = PrimeSpectrum.zeroLocus p.asIdeal := by
        change Y = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Y)
        rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hYclosed.closure_eq]
      obtain ⟨q, hqE, hqY⟩ := hEY
      have hpq : p.asIdeal ≤ q.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).1 (hY ▸ hqY)
      obtain ⟨U, hUopen, hUne, hUsub⟩ :=
        h p (isRegularLocalRing_atPrime_of_le p.asIdeal q.asIdeal hpq hqE)
      exact ⟨U, hUopen, hY ▸ hUne, fun x hx ↦ (hUsub (hY ▸ hx)).2⟩

/-- Let `p ⊆ q` be primes of a Noetherian ring `R`.  If `p R_q` has at most `height p` generators
and `R_q / p R_q` is regular, then `R_q` is regular. -/
private theorem isRegularLocalRing_of_quotient {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p q : Ideal R) [p.IsPrime] [q.IsPrime] (hpq : p ≤ q)
    (hgen : ((p.map (algebraMap R (Localization.AtPrime q))).spanFinrank : ℕ∞) ≤ p.height)
    (hreg : IsRegularLocalRing (Localization.AtPrime q ⧸
      p.map (algebraMap R (Localization.AtPrime q)))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let A := Localization.AtPrime q
  let I := p.map (algebraMap R A)
  have : (q.map (Ideal.Quotient.mk p)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hpq
  have hdim : ringKrullDim (A ⧸ I) = (q.map (Ideal.Quotient.mk p)).height := by
    have : IsLocalization.AtPrime A
        ((q.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p)) := by
      simpa only [Ideal.comap_map_mk hpq] using (inferInstance : IsLocalization.AtPrime A q)
    have h := ringKrullDim_quotient_map_ker_eq_height (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective (q.map (Ideal.Quotient.mk p)) A
    rwa [Ideal.mk_ker] at h
  have hspan := IsLocalRing.spanFinrank_maximalIdeal_le_add A (A ⧸ I) (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker] at hspan
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  calc
    ((IsLocalRing.maximalIdeal A).spanFinrank : WithBot ℕ∞)
      ≤ (I.spanFinrank : WithBot ℕ∞) + (IsLocalRing.maximalIdeal (A ⧸ I)).spanFinrank := by
        exact_mod_cast hspan
    _ ≤ (p.height : WithBot ℕ∞) + (IsLocalRing.maximalIdeal (A ⧸ I)).spanFinrank :=
        add_le_add_left (WithBot.coe_le_coe.mpr hgen) _
    _ = ((q.map (Ideal.Quotient.mk p)).height + p.height : ℕ∞) := by
        rw [hreg.spanFinrank_maximalIdeal, hdim, WithBot.coe_add, add_comm]
    _ ≤ (q.height : WithBot ℕ∞) :=
        WithBot.coe_le_coe.mpr (height_map_quotient_add_height_le p q hpq)
    _ = ringKrullDim A := (IsLocalization.AtPrime.ringKrullDim_eq_height q A).symm

/-- For primes `p ⊆ q` of `R`, the ring `R_q / p R_q` is regular if the local ring of `R / p` at the
image of `q` is. -/
private theorem isRegularLocalRing_quotient_map {R : Type*} [CommRing R] (p q : Ideal R) [q.IsPrime]
    (qbar : Ideal (R ⧸ p)) [qbar.IsPrime] (hcomap : qbar.comap (Ideal.Quotient.mk p) = q)
    (hreg : IsRegularLocalRing (Localization.AtPrime qbar)) :
    IsRegularLocalRing (Localization.AtPrime q ⧸
      p.map (algebraMap R (Localization.AtPrime q))) := by
  let A := Localization.AtPrime q
  let I := p.map (algebraMap R A)
  have hmem : ∀ x : R, Ideal.Quotient.mk p x ∈ qbar ↔ x ∈ q := by
    intro x
    rw [← Ideal.mem_comap, hcomap]
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ p) q.primeCompl = qbar.primeCompl := by
    rw [Algebra.algebraMapSubmonoid, Ideal.Quotient.algebraMap_eq]
    ext y
    simp only [Submonoid.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mt (hmem x).1 hx
    · intro hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨x, fun hx ↦ hy ((hmem x).2 hx), rfl⟩
  have hloc : IsLocalization.AtPrime (A ⧸ I) qbar := by
    rw [IsLocalization.AtPrime, ← hsub]
    infer_instance
  let e := IsLocalization.algEquiv qbar.primeCompl
      (Localization.AtPrime qbar) (A ⧸ I)
  have : IsRegularLocalRing (Localization.AtPrime qbar) := hreg
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

/-- An element of the extension of an ideal `I` to a localization is a multiple of the image of an
element of `I`. -/
private theorem exists_mem_span_singleton_of_mem_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (I : Ideal R) {z : S}
    (hz : z ∈ I.map (algebraMap R S)) :
    ∃ x ∈ I, z ∈ Ideal.span {algebraMap R S x} := by
  obtain ⟨⟨⟨x, hx⟩, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hz
  refine ⟨x, hx, (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units S t)).mp ?_⟩
  rw [ht]
  exact Ideal.mem_span_singleton_self _

/-- If the extension of an ideal `I` to a localization is finitely generated, then a least number of
generators can be taken in `I`. -/
private theorem exists_finset_generators_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (I : Ideal R) (hfg : (I.map (algebraMap R S)).FG) :
    ∃ t : Finset R, (↑t : Set R) ⊆ I ∧
      t.card ≤ (I.map (algebraMap R S)).spanFinrank ∧
      (Ideal.span (↑t : Set R)).map (algebraMap R S) = I.map (algebraMap R S) := by
  classical
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  have hx : ∀ y : {y : S // y ∈ s}, ∃ x ∈ I, (y : S) ∈ Ideal.span {algebraMap R S x} :=
    fun y ↦ exists_mem_span_singleton_of_mem_map M I (hspan ▸ Submodule.subset_span y.property)
  choose x hxmem hxspan using hx
  let t : Finset R := s.attach.image x
  have htI : (↑t : Set R) ⊆ I := by
    intro a ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ha
    exact hxmem y
  refine ⟨t, htI, ?_, ?_⟩
  · calc
      t.card ≤ s.attach.card := Finset.card_image_le
      _ = s.card := Finset.card_attach
      _ = _ := hcard
  · refine le_antisymm (Ideal.map_mono (Ideal.span_le.mpr htI)) ?_
    rw [← hspan]
    refine Submodule.span_le.mpr fun y hy ↦ (Ideal.span_le.mpr ?_) (hxspan ⟨y, hy⟩)
    rintro _ rfl
    exact Ideal.mem_map_of_mem _
      (Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)))

/-- Two ideals `J ⊆ I` of a Noetherian ring which agree in the local ring at `p` agree in the local
rings at the primes of a neighbourhood of `p`. -/
private theorem exists_notMem_forall_map_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I J p : Ideal R) [p.IsPrime] (hJI : J ≤ I)
    (hmap : J.map (algebraMap R (Localization.AtPrime p)) =
      I.map (algebraMap R (Localization.AtPrime p))) :
    ∃ g ∉ p, ∀ q : Ideal R, ∀ [q.IsPrime], g ∉ q →
      J.map (algebraMap R (Localization.AtPrime q)) =
        I.map (algebraMap R (Localization.AtPrime q)) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hx (y : R) (hy : y ∈ s) : ∃ m : p.primeCompl, (m : R) * y ∈ J := by
    have hy : algebraMap R (Localization.AtPrime p) y ∈
        J.map (algebraMap R (Localization.AtPrime p)) := by
      rw [hmap, ← hs]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span hy)
    obtain ⟨m, hm, hmy⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl
      (Localization.AtPrime p) J y).mp hy
    exact ⟨⟨m, hm⟩, hmy⟩
  choose m hm using hx
  let g : p.primeCompl := ∏ y ∈ s.attach, m y y.2
  refine ⟨g, g.property, fun q _ hg ↦ le_antisymm (Ideal.map_mono hJI) ?_⟩
  rw [← hs, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨d, hd⟩ : (m y hy : R) ∣ g := by
    simpa [g, Submonoid.coe_prod] using
      Finset.dvd_prod_of_mem (fun x : s ↦ (m x x.2 : R)) (Finset.mem_attach _ ⟨y, hy⟩)
  refine (Ideal.mul_unit_mem_iff_mem _
    (IsLocalization.map_units (Localization.AtPrime q) (⟨(g : R), hg⟩ : q.primeCompl))).mp ?_
  rw [← map_mul]
  refine Ideal.mem_map_of_mem _ ?_
  rw [hd, show y * (m y hy * d) = d * (m y hy * y) by ring]
  exact J.mul_mem_left d (hm y hy)

/-- If the local ring of a Noetherian ring at `p` is regular, then `p` has at most `height p`
generators in the local rings at the primes of a neighbourhood of `p`. -/
private theorem exists_notMem_forall_spanFinrank_map_le {R : Type*} [CommRing R]
    [IsNoetherianRing R] (p : Ideal R) [p.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime p)) :
    ∃ g ∉ p, ∀ q : Ideal R, ∀ [q.IsPrime], g ∉ q →
      ((p.map (algebraMap R (Localization.AtPrime q))).spanFinrank : ℕ∞) ≤ p.height := by
  classical
  let A := Localization.AtPrime p
  obtain ⟨t, htp, htcard, htmap⟩ := exists_finset_generators_map p.primeCompl p
    (IsNoetherian.noetherian (p.map (algebraMap R A)))
  obtain ⟨g, hg, hspread⟩ :=
    exists_notMem_forall_map_eq p (Ideal.span (t : Set R)) p (Ideal.span_le.mpr htp) htmap
  refine ⟨g, hg, fun q _ hgq ↦ ?_⟩
  have hmin : ((p.map (algebraMap R A)).spanFinrank : ℕ∞) = p.height := by
    have h := hreg.spanFinrank_maximalIdeal
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p),
      IsLocalization.AtPrime.ringKrullDim_eq_height p A] at h
    exact WithBot.coe_injective h
  have hcard : (p.map (algebraMap R (Localization.AtPrime q))).spanFinrank ≤ t.card := by
    rw [← hspread q hgq, Ideal.map_span, ← Finset.coe_image]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le
  exact (Nat.cast_le.mpr hcard).trans ((Nat.cast_le.mpr htcard).trans_eq hmin)

/-- A Noetherian ring is J-1 if its quotients by prime ideals are J-0. -/
@[stacks 07P9]
theorem isJ1_of_forall_quotient_isJ0 (R : Type u) [CommRing R] [IsNoetherianRing R]
    (h : ∀ p : PrimeSpectrum R, IsJ0 (R ⧸ p.asIdeal)) :
    IsJ1 R := by
  refine (isJ1_iff_zeroLocus_inter_regularLocus_contains_nonempty_open R).2 fun p hpreg ↦ ?_
  obtain ⟨g, hg, hgen⟩ := exists_notMem_forall_spanFinrank_map_le p.asIdeal hpreg
  obtain ⟨W, hWopen, ⟨w, hw⟩, hWreg⟩ := h p
  let f : R →+* (R ⧸ p.asIdeal) := Ideal.Quotient.mk p.asIdeal
  have hr : Set.range (PrimeSpectrum.comap f) = PrimeSpectrum.zeroLocus p.asIdeal := by
    rw [range_comap_of_surjective _ f Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  obtain ⟨U, hUopen, hUeq⟩ :=
    (PrimeSpectrum.isEmbedding_comap_of_surjective _ f Ideal.Quotient.mk_surjective).isInducing
      |>.image_eq_isOpen_inter_range hWopen
  rw [hr] at hUeq
  have hp : p ∈ PrimeSpectrum.comap f '' W := ⟨⊥, hWopen.stableUnderGeneralization
    ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le) hw, PrimeSpectrum.ext Ideal.mk_ker⟩
  rw [hUeq] at hp
  refine ⟨U ∩ PrimeSpectrum.basicOpen g, hUopen.inter PrimeSpectrum.isOpen_basicOpen,
    ⟨p, ⟨hp.1, hg⟩, hp.2⟩, fun q ⟨⟨hqU, hqD⟩, hqV⟩ ↦ ⟨hqV, ?_⟩⟩
  obtain ⟨r, hrW, rfl⟩ : q ∈ PrimeSpectrum.comap f '' W := hUeq ▸ ⟨hqU, hqV⟩
  exact isRegularLocalRing_of_quotient p.asIdeal _ hqV (hgen _ hqD)
    (isRegularLocalRing_quotient_map p.asIdeal _ r.asIdeal rfl (hWreg hrW))

/-! ### Descent and ascent of J-0 -/

/-- Let `A` be a regular algebra of finite type over a Noetherian domain `R` which contains `R`.
Then a localization of `R` at a nonzero element is regular. -/
private theorem exists_isRegularRing_localizationAway (R : Type u) (A : Type v) [CommRing R]
    [CommRing A] [IsDomain R] [IsDomain A] [IsNoetherianRing R] [Algebra R A]
    [Algebra.FiniteType R A] [IsRegularRing A] (hinj : Function.Injective (algebraMap R A)) :
    ∃ f : R, f ≠ 0 ∧ IsRegularRing (Localization.Away f) := by
  obtain ⟨f, hf0, hfree⟩ :=
    Module.exists_ne_zero_free_localizedModule_away (R := R) (S := A) (M := A)
  let M := Algebra.algebraMapSubmonoid A (Submonoid.powers f)
  let T := Localization M
  have : IsLocalizedModule (Submonoid.powers (algebraMap R A f)) (Algebra.linearMap A T) := by
    have h : IsLocalizedModule M (Algebra.linearMap A T) := inferInstance
    change IsLocalizedModule (Submonoid.map (algebraMap R A) (Submonoid.powers f)) _ at h
    simpa only [Submonoid.map_powers] using h
  have : IsLocalizedModule (Submonoid.powers f) ((Algebra.linearMap A T).restrictScalars R) :=
    IsLocalizedModule.restrictScalars_powers f (Algebra.linearMap A T)
  have : Module.Free (Localization.Away f) T :=
    hfree (Localization.Away f) T ((Algebra.linearMap A T).restrictScalars R)
  have : IsRegularRing T := isRegularRing_localization_of_subset_regularLocus M
    fun _ ↦ IsRegularRing.isRegularLocalRing_localization _
  have hM : M ≤ nonZeroDivisors A := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinj).mpr
      (nonZeroDivisors.ne_zero (powers_le_nonZeroDivisors_of_noZeroDivisors hf0 hx)))
  have : Nontrivial T := (IsLocalization.injective T hM).nontrivial
  exact ⟨f, hf0, IsRegularRing.of_faithfullyFlat T⟩

/-- A Noetherian domain `R` is J-0 if a domain of finite type over `R` which contains `R` is. -/
@[stacks 07PA]
theorem isJ0_of_injective_finiteType (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsNoetherianRing R] [Algebra R S] [Algebra.FiniteType R S]
    (hinj : Function.Injective (algebraMap R S)) (hS : IsJ0 S) :
    IsJ0 R := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  obtain ⟨g, hg, hreg⟩ := exists_regular_localizationAway S hS
  let Sg := Localization.Away g
  have : IsDomain Sg := IsLocalization.Away.isDomain Sg hg
  have hR : Function.Injective (algebraMap R Sg) := by
    rw [IsScalarTower.algebraMap_eq R S Sg]
    exact (IsLocalization.injective Sg (powers_le_nonZeroDivisors_of_noZeroDivisors hg)).comp hinj
  obtain ⟨f, hf, hRf⟩ := exists_isRegularRing_localizationAway R Sg hR
  have : IsDomain (Localization.Away f) := IsLocalization.Away.isDomain _ hf
  exact isJ0_of_isLocalizationAway R (Localization.Away f) f (isJ0_of_isRegularRing _)

/-- Let `A` be a smooth algebra over a ring `R`, and `f` an element of `R` with `R_f` regular.  Then
`A_f` is regular. -/
private theorem isRegularRing_localizationAway_of_smooth (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.Smooth R A] (f : R) [IsRegularRing (Localization.Away f)] :
    IsRegularRing (Localization.Away (algebraMap R A f)) := by
  let Rf := Localization.Away f
  let T := Localization.Away (algebraMap R A f)
  let : Algebra Rf T := (IsLocalization.Away.map Rf T (algebraMap R A) f).toAlgebra
  have hf : Submonoid.powers f ≤
      (Submonoid.powers (algebraMap R A f)).comap (algebraMap R A) :=
    Submonoid.powers_le.mpr (Submonoid.mem_powers _)
  have : IsScalarTower R Rf T := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsScalarTower.algebraMap_apply R A T r).trans (IsLocalization.map_eq hf r).symm
  have : Algebra.FormallySmooth R T := Algebra.FormallySmooth.comp R A T
  have : Algebra.FinitePresentation R T := Algebra.FinitePresentation.trans R A T
  have : Algebra.FiniteType R Rf := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers f) Rf
  have : Algebra.Smooth Rf T :=
    ⟨Algebra.FormallySmooth.localization_base (Submonoid.powers f),
      Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R Rf T⟩
  exact Algebra.isRegularRing_of_smooth Rf T

/-- Let `S` be a domain of finite type over a Noetherian domain `R` which contains `R`, such that
the extension `L / K` of the fraction fields is separable.  If `R` is J-0, then so is `S`. -/
private theorem isJ0_of_isSeparableExtension (R S K L : Type*) [CommRing R] [IsNoetherianRing R]
    [IsDomain R] [CommRing S] [IsDomain S] [Field K] [Field L] [Algebra R S]
    [Algebra.FiniteType R S] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    [Algebra R L] [Algebra K L] [IsScalarTower R S L] [IsScalarTower R K L]
    [Algebra.IsSeparableExtension K L] (hR : IsJ0 R) (hRS : Function.Injective (algebraMap R S)) :
    IsJ0 S := by
  have hsm : Algebra.IsSmoothAt R (⊥ : Ideal S) :=
    (Algebra.isSmoothAt_bot_iff_isSeparableExtension R S K L).mpr inferInstance
  obtain ⟨f, hf, hRf⟩ := exists_regular_localizationAway R hR
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨g, hg, hSg⟩ := hsm.exists_notMem_smooth R (⊥ : Ideal S)
  have hg0 : g ≠ 0 := by simpa using hg
  let Sg := Localization.Away g
  have : IsDomain Sg := IsLocalization.Away.isDomain Sg hg0
  have hinj : Function.Injective (algebraMap R Sg) := by
    rw [IsScalarTower.algebraMap_eq R S Sg]
    exact (IsLocalization.injective Sg (powers_le_nonZeroDivisors_of_noZeroDivisors hg0)).comp hRS
  have : IsDomain (Localization.Away (algebraMap R Sg f)) :=
    IsLocalization.Away.isDomain _ ((map_ne_zero_iff _ hinj).mpr hf)
  have := isRegularRing_localizationAway_of_smooth R Sg f
  exact isJ0_of_isLocalizationAway S Sg g
    (isJ0_of_isLocalizationAway Sg (Localization.Away (algebraMap R Sg f)) (algebraMap R Sg f)
      (isJ0_of_isRegularRing _))

/-- Let `S` be a domain of finite type over a Noetherian domain `R` which contains `R`, such that
the extension of the fraction fields is separable.  If `R` is J-0, then so is `S`. -/
@[stacks 07PB, ega "IV 6.12.4.1"]
theorem isJ0_of_finiteType_injective_of_isSeparable_fractionRing
    (R S : Type*) [CommRing R] [IsNoetherianRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.FiniteType R S]
    (hR : IsJ0 R) (hRS : Function.Injective (algebraMap R S))
    (hsep :
      letI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hRS
      letI : Algebra (FractionRing R) (FractionRing S) :=
        FractionRing.liftAlgebra R (FractionRing S)
      Algebra.IsSeparableExtension (FractionRing R) (FractionRing S)) :
    IsJ0 S := by
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hRS
  let : Algebra (FractionRing R) (FractionRing S) := FractionRing.liftAlgebra R (FractionRing S)
  have := hsep
  exact isJ0_of_isSeparableExtension R S (FractionRing R) (FractionRing S) hR hRS

/-! ### Characterizations of J-2 -/

/-- A finite extension `L` of the fraction field of a domain `A` is the fraction field of a finite
`A`-subalgebra. -/
@[ega "IV 12.1.1.3" "partial"]
theorem Algebra.exists_finite_subalgebra_isFractionRing (A : Type*) [CommRing A] [IsDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (L : Type*) [Field L] [Algebra K L]
    [Module.Finite K L] [Algebra A L] [IsScalarTower A K L] :
    ∃ B : Subalgebra A L, Module.Finite A B ∧ IsFractionRing B L := by
  classical
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
  let B : Subalgebra A L := Algebra.adjoin A (Set.range b)
  have hfin : Module.Finite A B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range b) (Set.forall_mem_range.2 hb)
  have hinj : Function.Injective (algebraMap B L) := Subtype.val_injective
  let : FaithfulSMul B L :=
    (faithfulSMul_iff_algebraMap_injective B L).mpr hinj
  have hfrac : IsFractionRing B L := by
    refine IsFractionRing.of_field B L fun z ↦ ?_
    have hz : z ∈ Submodule.span K (Set.range b) := by
      rw [b.span_eq]
      trivial
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span
      (nonZeroDivisors A) K (Set.range b) z hz
    have hmem : (t : A) • z ∈ B := Algebra.span_le_adjoin A _ ht
    refine ⟨⟨(t : A) • z, hmem⟩, algebraMap A B t, ?_⟩
    have ht0 : algebraMap A L (t : A) ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply A K L]
      exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
          (nonZeroDivisors.ne_zero t.2))
    change z = ((t : A) • z) / algebraMap A L t
    rw [Algebra.smul_def]
    exact (mul_div_cancel_left₀ z ht0).symm
  exact ⟨B, hfin, hfrac⟩

/-- A finite extension of the residue field at a prime of `R` is the fraction field of a finite
`R`-subalgebra. -/
private theorem exists_finite_subalgebra_residueField
    (R : Type*) [CommRing R] (p : PrimeSpectrum R)
    (L : Type*) [Field L] [Algebra p.asIdeal.ResidueField L]
    [Module.Finite p.asIdeal.ResidueField L] [Algebra R L]
    (hRL : algebraMap R L =
      (algebraMap p.asIdeal.ResidueField L).comp
        (algebraMap R p.asIdeal.ResidueField)) :
    ∃ B : Subalgebra R L, Module.Finite R B ∧ IsFractionRing B L := by
  let A := R ⧸ p.asIdeal
  let K := p.asIdeal.ResidueField
  let : Algebra A L :=
    ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have hAKL : IsScalarTower A K L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hRAL : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq (DFunLike.congr_fun hRL)
  obtain ⟨B, hBfin, hBfrac⟩ :=
    Algebra.exists_finite_subalgebra_isFractionRing A K L
  refine ⟨B.restrictScalars R, ?_, hBfrac⟩
  change Module.Finite R B
  exact Module.Finite.trans A B

/-- Let `K` and `L` be the fraction fields of `A` and `B`, both contained in a field `E`.  A product
of quotients of `A` and `B` in `E` is a quotient of elements of the image of `B ⊗ A`. -/
private theorem exists_productMap_eq_div {R A B k K L E : Type*} [CommRing R] [CommRing A]
    [CommRing B] [IsDomain A] [IsDomain B] [Algebra R A] [Algebra R B] [Field k] [Field K] [Field L]
    [Field E] [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] [Algebra R E]
    {fA : A →ₐ[R] E} {fB : B →ₐ[R] E} [Algebra k K] [Algebra k L] [Algebra k E] {gK : K →ₐ[k] E}
    {gL : L →ₐ[k] E} (hA : ∀ a, fA a = gK (algebraMap A K a))
    (hB : ∀ b, fB b = gL (algebraMap B L b)) (t : L ⊗[k] K) :
    ∃ a b : B ⊗[R] A, Algebra.TensorProduct.productMap fB fA b ≠ 0 ∧
      Algebra.TensorProduct.productMap gL gK t =
        Algebra.TensorProduct.productMap fB fA a / Algebra.TensorProduct.productMap fB fA b := by
  induction t using TensorProduct.inductionOn with
  | tmul l x =>
    obtain ⟨bn, bd, hbd, rfl⟩ := IsFractionRing.div_surjective B l
    obtain ⟨an, ad, had, rfl⟩ := IsFractionRing.div_surjective A x
    refine ⟨bn ⊗ₜ an, bd ⊗ₜ ad, ?_, ?_⟩
    · rw [Algebra.TensorProduct.productMap_apply_tmul, hB, hA]
      exact mul_ne_zero
        ((map_ne_zero gL).2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbd))
        ((map_ne_zero gK).2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors had))
    · simp only [Algebra.TensorProduct.productMap_apply_tmul, map_div₀, hB, hA]
      exact div_mul_div_comm _ _ _ _
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨a₁, b₁, hb₁, ht₁⟩ := ih₁
    obtain ⟨a₂, b₂, hb₂, ht₂⟩ := ih₂
    refine ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb₁ hb₂
    · rw [map_add, ht₁, ht₂, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb₁ hb₂]

/-- Let `K` and `L` be the fraction fields of `A` and `B`, both contained in a field `E`.  If `K`
and `L` generate `E` as a ring, then `E` is the fraction field of the image of `B ⊗ A`. -/
private theorem isFractionRing_range_productMap (R : Type*) [CommRing R] (A B : Type*) [CommRing A]
    [CommRing B] [IsDomain A] [IsDomain B] [Algebra R A] [Algebra R B] (k K L E : Type*) [Field k]
    [Field K] [Field L] [Field E] [Algebra A K] [IsFractionRing A K] [Algebra B L]
    [IsFractionRing B L] [Algebra R E] (fA : A →ₐ[R] E) (fB : B →ₐ[R] E) [Algebra k K] [Algebra k L]
    [Algebra k E] (gK : K →ₐ[k] E) (gL : L →ₐ[k] E) (hA : ∀ a, fA a = gK (algebraMap A K a))
    (hB : ∀ b, fB b = gL (algebraMap B L b))
    (hsurj : Function.Surjective (Algebra.TensorProduct.productMap gL gK)) :
    IsFractionRing (Algebra.TensorProduct.productMap fB fA).range E := by
  let T := (Algebra.TensorProduct.productMap fB fA).range
  have : FaithfulSMul T E := (faithfulSMul_iff_algebraMap_injective T E).mpr Subtype.val_injective
  refine IsFractionRing.of_field T E fun x ↦ ?_
  obtain ⟨t, rfl⟩ := hsurj x
  obtain ⟨a, b, -, h⟩ := exists_productMap_eq_div hA hB t
  exact ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, h⟩

/-- A domain which is J-1 is J-0. -/
private theorem isJ0_of_isJ1 (A : Type u) [CommRing A] [IsDomain A] (h : IsJ1 A) : IsJ0 A := by
  refine ⟨{x | IsRegularLocalRing (Localization.AtPrime x.asIdeal)}, h, ?_, fun _ hx ↦ hx⟩
  refine ⟨⟨⊥, inferInstance⟩, ?_⟩
  change IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal A))
  have : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
    simpa [Ideal.primeCompl_bot] using
      (inferInstance : IsLocalization (⊥ : Ideal A).primeCompl
        (Localization.AtPrime (⊥ : Ideal A)))
  let : Field (Localization.AtPrime (⊥ : Ideal A)) := IsFractionRing.toField A
  infer_instance

/-- A Noetherian ring is J-2 if every domain of finite type over it is J-0. -/
private theorem isJ2_of_domain_isJ0 (R : Type u) [CommRing R] [IsNoetherianRing R]
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.FiniteType R S] [IsDomain S], IsJ0 S) :
    IsJ2 R := by
  intro S _ _ _
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  refine isJ1_of_forall_quotient_isJ0 S fun q ↦ ?_
  have : Algebra.FiniteType R (S ⧸ q.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R q.asIdeal) Ideal.Quotient.mk_surjective
  exact h (S ⧸ q.asIdeal)

/-- Let `B` and `S` be domains over a Noetherian ring `R`, with `B` finite and `S` of finite type,
let `K` and `k'` be the fraction fields of `S` and `B`, and `K'` a field which contains both and is
generated by them as a ring.  If `K' / k'` is separable and `B` is J-0, then `S` is J-0. -/
private theorem isJ0_of_isSeparableExtension_of_finite {R S B k K k' K' : Type u} [CommRing R]
    [IsNoetherianRing R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.FiniteType R S]
      [CommRing B]
    [IsDomain B] [Algebra R B] [Module.Finite R B] [Field k] [Field K] [Field k'] [Field K']
      [Algebra S K]
    [IsFractionRing S K] [Algebra B k'] [IsFractionRing B k'] [Algebra R K'] [Algebra k K]
    [Algebra k k'] [Algebra k K'] [Algebra K K'] [Algebra k' K'] [IsScalarTower k K K']
    [IsScalarTower k k' K'] [Algebra.IsSeparableExtension k' K'] {fS : S →ₐ[R] K'} {fB : B →ₐ[R] K'}
    (hS : ∀ s, fS s = algebraMap K K' (algebraMap S K s))
    (hB : ∀ b, fB b = algebraMap k' K' (algebraMap B k' b))
    (hsurj : Function.Surjective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k k' K') (IsScalarTower.toAlgHom k K K'))) (hJ : IsJ0 B) :
    IsJ0 S := by
  let f := Algebra.TensorProduct.productMap fB fS
  have hT : IsFractionRing f.range K' := isFractionRing_range_productMap R S B k K k' K' fS fB
    (IsScalarTower.toAlgHom k K K') (IsScalarTower.toAlgHom k k' K') hS hB hsurj
  let iS : S →ₐ[R] f.range := f.rangeRestrict.comp Algebra.TensorProduct.includeRight
  let iB : B →ₐ[R] f.range := f.rangeRestrict.comp Algebra.TensorProduct.includeLeft
  have hiS : algebraMap K K' ∘ algebraMap S K = Subtype.val ∘ iS := funext fun s ↦
    (hS s).symm.trans (Algebra.TensorProduct.productMap_right_apply fB fS s).symm
  have hiB : algebraMap k' K' ∘ algebraMap B k' = Subtype.val ∘ iB := funext fun b ↦
    (hB b).symm.trans (Algebra.TensorProduct.productMap_left_apply fB fS b).symm
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have : Algebra.FiniteType R (B ⊗[R] S) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : Algebra.FiniteType R f.range :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : Algebra B f.range := iB.toAlgebra
  let : Algebra S f.range := iS.toAlgebra
  let : Algebra B K' := ((algebraMap k' K').comp (algebraMap B k')).toAlgebra
  have : IsScalarTower B k' K' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower B f.range K' := IsScalarTower.of_algebraMap_eq (congrFun hiB)
  have : IsScalarTower R B f.range := IsScalarTower.of_algebraMap_eq fun r ↦ (iB.commutes r).symm
  have : IsScalarTower R S f.range := IsScalarTower.of_algebraMap_eq fun r ↦ (iS.commutes r).symm
  have : Algebra.FiniteType B f.range := .of_restrictScalars_finiteType R B f.range
  have : Algebra.FiniteType S f.range := .of_restrictScalars_finiteType R S f.range
  exact isJ0_of_injective_finiteType S f.range
    (.of_comp (f := Subtype.val)
      (hiS ▸ (algebraMap K K').injective.comp (IsFractionRing.injective S K)))
    (isJ0_of_isSeparableExtension B f.range k' K' hJ
      (.of_comp (f := Subtype.val)
        (hiB ▸ (algebraMap k' K').injective.comp (IsFractionRing.injective B k'))))

/-- Condition (4) of `isJ2_tfae` implies condition (2): a domain `S` of finite type over `R` is J-0
if each finite purely inseparable extension of a residue field of `R` is the fraction field of a
finite `R`-algebra which is J-0. -/
private theorem isJ0_of_forall_isPurelyInseparable (R : Type u) [CommRing R] [IsNoetherianRing R]
    (h : ∀ (p : PrimeSpectrum R) (L : Type u) [Field L]
      [Algebra p.asIdeal.ResidueField L] [Module.Finite p.asIdeal.ResidueField L]
      [IsPurelyInseparable p.asIdeal.ResidueField L],
      letI : Algebra R L := ((algebraMap p.asIdeal.ResidueField L).comp
        (algebraMap R p.asIdeal.ResidueField)).toAlgebra
      ∃ R' : Subalgebra R L, Module.Finite R R' ∧ IsJ0 R' ∧ IsFractionRing R' L)
    (S : Type u) [CommRing S] [Algebra R S] [Algebra.FiniteType R S] [IsDomain S] : IsJ0 S := by
  let q : PrimeSpectrum S := ⟨⊥, inferInstance⟩
  let p : PrimeSpectrum R := q.comap (algebraMap R S)
  let k := p.asIdeal.ResidueField
  let K := q.asIdeal.ResidueField
  let : Algebra k K := (Ideal.ResidueField.map p.asIdeal q.asIdeal (algebraMap R S) rfl).toAlgebra
  have hk (r : R) : algebraMap k K (algebraMap R k r) = algebraMap S K (algebraMap R S r) :=
    Ideal.ResidueField.map_algebraMap p.asIdeal q.asIdeal (algebraMap R S) rfl r
  have : IsScalarTower R k K := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsScalarTower.algebraMap_apply R S K r).trans (hk r).symm
  have : Algebra.EssFiniteType R K := Algebra.EssFiniteType.comp R S K
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp R k K
  obtain ⟨K', k', -, -, hkfin, hkpi, hksep, -, hsurj, -⟩ :=
    exists_isPurelyInseparable_and_isSeparableExtension_of_essFiniteType k K (AlgebraicClosure K)
  let : Algebra R k' := ((algebraMap k k').comp (algebraMap R k)).toAlgebra
  obtain ⟨B, hBfin, hBJ0, hBfrac⟩ := h p k'
  let : Algebra R K' := ((algebraMap k' K').comp (algebraMap R k')).toAlgebra
  let fS : S →ₐ[R] K' :=
    { toRingHom := (algebraMap K K').comp (algebraMap S K)
      commutes' := fun r ↦ (congrArg (algebraMap K K') (hk r)).symm.trans
        (((IsScalarTower.algebraMap_apply k K K' _).symm.trans
          (IsScalarTower.algebraMap_apply k k' K' _))) }
  let fB : B →ₐ[R] K' :=
    { toRingHom := (algebraMap k' K').comp (algebraMap B k')
      commutes' := fun _ ↦ rfl }
  exact isJ0_of_isSeparableExtension_of_finite (k := k) (K := K) (k' := k') (fS := fS) (fB := fB)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hsurj hBJ0

/-- For a Noetherian ring `R` the following are equivalent: `R` is J-2; every domain of finite type
over `R` is J-0; every finite `R`-algebra is J-1; every finite purely inseparable extension of a
residue field of `R` is the fraction field of a finite `R`-subalgebra which is J-0. -/
@[stacks 07PC, ega "IV 6.12.4"]
theorem isJ2_tfae (R : Type u) [CommRing R] [IsNoetherianRing R] :
    List.TFAE
      [ IsJ2 R,
        ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.FiniteType R S] [IsDomain S],
          IsJ0 S,
        ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
          IsJ1 S,
        ∀ (p : PrimeSpectrum R) (L : Type u) [Field L]
          [Algebra p.asIdeal.ResidueField L] [Module.Finite p.asIdeal.ResidueField L]
          [IsPurelyInseparable p.asIdeal.ResidueField L],
          letI : Algebra R L :=
            ((algebraMap p.asIdeal.ResidueField L).comp
              (algebraMap R p.asIdeal.ResidueField)).toAlgebra
          ∃ R' : Subalgebra R L,
            Module.Finite R R' ∧ IsJ0 R' ∧ IsFractionRing R' L ] := by
  tfae_have 1 → 2 := fun h S _ _ _ _ ↦ isJ0_of_isJ1 S (h S)
  tfae_have 2 → 1 := isJ2_of_domain_isJ0 R
  tfae_have 1 → 3 := fun h S _ _ _ ↦
    have : Algebra.FiniteType R S := Module.Finite.finiteType S
    h S
  tfae_have 3 → 4 := by
    intro h p L _ _ _ _
    let : Algebra R L :=
      ((algebraMap p.asIdeal.ResidueField L).comp
        (algebraMap R p.asIdeal.ResidueField)).toAlgebra
    obtain ⟨B, hBfin, hBfrac⟩ := exists_finite_subalgebra_residueField R p L rfl
    exact ⟨B, hBfin, isJ0_of_isJ1 B (h B), hBfrac⟩
  tfae_have 4 → 2 := fun h S _ _ _ _ ↦ isJ0_of_forall_isPurelyInseparable R h S
  tfae_finish

end
