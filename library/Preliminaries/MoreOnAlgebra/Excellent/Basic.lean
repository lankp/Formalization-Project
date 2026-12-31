/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Excellent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Catenary
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Localization
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Serre.FaithfullyFlatDescent
public import Preliminaries.MoreOnAlgebra.AscentAlongRegularRingHom
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuasiFinite
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuotientCompletion
public import Preliminaries.MoreOnAlgebra.GRing.EssFiniteType
import Preliminaries.MoreOnAlgebra.Catenary.Formal
import Preliminaries.MoreOnAlgebra.Catenary.Henselization

/-!
# Quasi-excellent and excellent rings

A ring is quasi-excellent if it is Noetherian, a G-ring and J-2, and excellent if it is also
universally catenary. Both properties pass to algebras essentially of finite type.

## Main definitions

* `IsQuasiExcellent`: quasi-excellent rings.
* `IsExcellent`: excellent rings.

## Main results

* `isQuasiExcellent_and_isExcellent_of_essFiniteType`: algebras essentially of finite type.
* `isNagataRing_of_isQuasiExcellent`: a quasi-excellent ring is Nagata.
* `isExcellent_of_standard_classes_and_finiteType`: fields, complete local rings, the integers and
  Dedekind domains of characteristic zero are excellent.

## References

* [Stacks Project, Tag 07QT](https://stacks.math.columbia.edu/tag/07QT)
* [Stacks Project, Tag 07QU](https://stacks.math.columbia.edu/tag/07QU)
* [Stacks Project, Tag 07QV](https://stacks.math.columbia.edu/tag/07QV)
* [Stacks Project, Tag 07QW](https://stacks.math.columbia.edu/tag/07QW)
-/

@[expose] public section

universe u v

/-- A ring is quasi-excellent if it is Noetherian, a G-ring and J-2. -/
@[stacks 07QT "(1)", ega "IV 7.8.2" "(ii), (iii)"]
def IsQuasiExcellent (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ IsGRing R ∧ IsJ2 R

/-- A ring is excellent if it is quasi-excellent and universally catenary. -/
@[stacks 07QT "(2)", ega "IV 7.8.2"]
def IsExcellent (R : Type u) [CommRing R] : Prop :=
  IsQuasiExcellent R ∧ Ring.IsUniversallyCatenary R

/-- A localization of a J-1 ring is J-1. -/
private lemma isJ1_of_isLocalization
    (A : Type*) [CommRing A] (M : Submonoid A)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B]
    (h : IsJ1 A) : IsJ1 B := by
  have hopen := h.preimage (PrimeSpectrum.continuous_comap (algebraMap A B))
  change IsOpen {p : PrimeSpectrum B |
    IsRegularLocalRing (Localization.AtPrime p.asIdeal)}
  convert hopen using 1
  ext p
  let : IsLocalization.AtPrime (Localization.AtPrime p.asIdeal)
      (p.asIdeal.comap (algebraMap A B)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (T := Localization.AtPrime p.asIdeal) p.asIdeal
  let e := IsLocalization.algEquiv
    (p.asIdeal.comap (algebraMap A B)).primeCompl
    (Localization.AtPrime (p.asIdeal.comap (algebraMap A B)))
    (Localization.AtPrime p.asIdeal)
  change IsRegularLocalRing (Localization.AtPrime p.asIdeal) ↔
    IsRegularLocalRing (Localization.AtPrime (p.asIdeal.comap (algebraMap A B)))
  exact ⟨fun _ ↦ IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv,
    fun _ ↦ IsRegularLocalRing.of_ringEquiv e.toRingEquiv⟩

/-- Let `S` be essentially of finite type over `R` and `T` of finite type over `S`. Then `T` is a
localization of a ring that is isomorphic to an `R`-algebra of finite type in the universe of `R`.
-/
private lemma exists_isLocalization_of_finiteType
    (R : Type u) (S : Type v) (T : Type v) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra.EssFiniteType R S] [Algebra S T] [Algebra.FiniteType S T] :
    ∃ (T₀ : Type v) (_ : CommRing T₀) (M : Submonoid T₀) (_ : Algebra T₀ T)
      (_ : IsLocalization M T) (T₁ : Type u) (_ : CommRing T₁) (_ : Algebra R T₁)
      (_ : Algebra.FiniteType R T₁), Nonempty (T₁ ≃+* T₀) := by
  let : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType S T := Algebra.EssFiniteType.of_finiteType S T
  have : Algebra.EssFiniteType R T := Algebra.EssFiniteType.comp R S T
  obtain ⟨T₀, M, hT₀, hloc⟩ :=
    (Algebra.essFiniteType_iff_exists_subalgebra R T).mp inferInstance
  have : Small.{u} T₀ := Algebra.FiniteType.small (R := R) (S := T₀)
  exact ⟨T₀, inferInstance, M, inferInstance, hloc, Shrink.{u} T₀, inferInstance, inferInstance,
    Algebra.FiniteType.equiv inferInstance (Shrink.algEquiv R T₀).symm,
    ⟨(Shrink.algEquiv R T₀).toRingEquiv⟩⟩

/-- An algebra essentially of finite type over a J-2 ring is J-2. -/
private lemma isJ2_of_essFiniteType
    (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S]
    (hR : IsJ2 R) : IsJ2 S := by
  intro T _ _ _
  obtain ⟨T₀, _, M, _, _, T₁, _, _, _, ⟨e⟩⟩ := exists_isLocalization_of_finiteType R S T
  exact isJ1_of_isLocalization T₀ M T (isJ1_of_ringEquiv e (hR T₁))

/-- A localization of a catenary ring is catenary. See also [EGA, 0 16.1.4] and [EGA, IV 5.6.3]. -/
private lemma isCatenary_of_isLocalization
    (A : Type*) [CommRing A] (M : Submonoid A)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B]
    (hA : Ring.IsCatenary A) : Ring.IsCatenary B := by
  let e : PrimeSpectrum B ↪o PrimeSpectrum A :=
    { toFun := PrimeSpectrum.comap (algebraMap A B)
      inj' := PrimeSpectrum.localization_comap_injective B M
      map_rel_iff' := by
        intro p q
        change p.asIdeal.under A ≤ q.asIdeal.under A ↔ p.asIdeal ≤ q.asIdeal
        refine ⟨fun hpq ↦ ?_, Ideal.comap_mono (f := algebraMap A B)⟩
        rw [← IsLocalization.map_under M B p.asIdeal,
          ← IsLocalization.map_under M B q.asIdeal]
        exact Ideal.map_mono hpq }
  have he : (Set.range e).OrdConnected := by
    rw [show Set.range e =
      {p : PrimeSpectrum A | Disjoint (M : Set A) p.asIdeal} from
        PrimeSpectrum.localization_comap_range B M]
    refine ⟨?_⟩
    rintro _ _ q hq x ⟨-, hxq⟩
    change Disjoint (M : Set A) q.asIdeal at hq
    change Disjoint (M : Set A) x.asIdeal
    rw [Set.disjoint_left] at hq ⊢
    intro a ha hax
    exact hq ha (hxq hax)
  intro p q hpq
  exact DCAG.Catenary.SurjectiveImage.IsCatenaryAt.of_image e he
    (hA (e p) (e q) (e.monotone hpq))

/-- An algebra essentially of finite type over a universally catenary ring is universally catenary.
-/
private lemma isUniversallyCatenary_of_essFiniteType
    (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S]
    (hR : Ring.IsUniversallyCatenary R) : Ring.IsUniversallyCatenary S := by
  intro T _ _ _
  obtain ⟨T₀, _, M, _, _, T₁, _, _, _, ⟨e⟩⟩ := exists_isLocalization_of_finiteType R S T
  exact isCatenary_of_isLocalization T₀ M T
    (DCAG.Catenary.isCatenary_of_ringEquiv e (hR T₁))

/-- An algebra essentially of finite type over a quasi-excellent ring is quasi-excellent, and over
an excellent ring excellent. See also [EGA, IV 7.8.3] and [EGA, IV 7.8.4]. -/
@[stacks 07QU]
theorem isQuasiExcellent_and_isExcellent_of_essFiniteType
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] :
    (IsQuasiExcellent R → IsQuasiExcellent S) ∧
      (IsExcellent R → IsExcellent S) := by
  have hq : IsQuasiExcellent R → IsQuasiExcellent S := by
    rintro ⟨_, hg, hj2⟩
    exact ⟨Algebra.EssFiniteType.isNoetherianRing R S, isGRing_of_essFiniteType hg,
      isJ2_of_essFiniteType R S hj2⟩
  exact ⟨hq, fun h ↦ ⟨hq h.1, isUniversallyCatenary_of_essFiniteType R S h.2⟩⟩

/-- A Noetherian J-1 domain has a localization at one nonzero element that is integrally closed. -/
private theorem exists_isIntegrallyClosed_away_of_isJ1
    (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hA : IsJ1 A) :
    ∃ f : A, f ≠ 0 ∧ IsIntegrallyClosed (Localization.Away f) := by
  let η : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ {x : PrimeSpectrum A |
      IsRegularLocalRing (Localization.AtPrime x.asIdeal)} := by
    change IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal A))
    let : Field (Localization.AtPrime (⊥ : Ideal A)) := IsField.toField <| by
      simp [IsLocalRing.isField_iff_maximalIdeal_eq,
        ← Localization.AtPrime.map_eq_maximalIdeal]
    infer_instance
  obtain ⟨V, ⟨f, rfl⟩, hηf, hfV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hη hA
  have hf : f ≠ 0 := by simpa [η] using hηf
  refine ⟨f, hf, ?_⟩
  have : IsDomain (Localization.Away f) := IsLocalization.Away.isDomain _ hf
  have : IsRegularRing (Localization.Away f) := (isRegularRing_iff.mpr fun p hp ↦ by
    have hfc : f ∉ p.comap (algebraMap A (Localization.Away f)) := by
      rw [Ideal.mem_comap]
      intro hf
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hf
        (IsLocalization.Away.algebraMap_isUnit f))
    have hreg : IsRegularLocalRing
        (Localization.AtPrime (p.comap (algebraMap A (Localization.Away f)))) :=
      hfV (show (⟨p.comap (algebraMap A (Localization.Away f)), inferInstance⟩ :
        PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen f by simpa using hfc)
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
        (Submonoid.powers f) p).toRingEquiv)
  exact IsRegularRing.isIntegrallyClosed _

/-- A quasi-excellent domain is N-1. -/
private theorem isN1_of_isQuasiExcellent_domain
    (A : Type u) [CommRing A] [IsDomain A]
    (hA : IsQuasiExcellent A) : IsN1 A := by
  have : IsNoetherianRing A := hA.1
  refine (isN1_iff_exists_isIntegrallyClosed_away_and_forall_isN1_atPrime A).2
    ⟨exists_isIntegrallyClosed_away_of_isJ1 A (hA.2.2 A), fun m hm ↦ ?_⟩
  let B := Localization.AtPrime m
  let C := AdicCompletion (IsLocalRing.maximalIdeal B) B
  exact (isAnalyticallyUnramified_iff_minimalPrimes_and_isN1 B).2
    (isReduced_of_isRegularRingHom (algebraMap B C) (hA.2.1.2 m))

/-- A quasi-excellent ring is a Nagata ring. See also [EGA, IV 7.8.3]. -/
@[stacks 07QV, ega "IV 7.8.4" "(iii)"]
theorem isNagataRing_of_isQuasiExcellent {R : Type u} [CommRing R]
    (hR : IsQuasiExcellent R) : IsNagataRing R := by
  have : IsNoetherianRing R := hR.1
  apply ((isNagataRing_tfae (R := R)).out 3 1).mp
  refine ⟨isUniversallyJapaneseRing_of_forall_isN1 R ?_, inferInstance⟩
  intro S _ _ _ _
  exact isN1_of_isQuasiExcellent_domain S
    (isQuasiExcellent_and_isExcellent_of_essFiniteType.1 hR)

/-- A regular ring is universally catenary. See also [EGA, IV 5.6.4]. -/
private theorem isUniversallyCatenary_of_isRegularRing
    (R : Type u) [CommRing R] [IsRegularRing R] : Ring.IsUniversallyCatenary R :=
  isUniversallyCatenary_of_forall_isMaximalCohenMacaulay R fun p _ ↦
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (Localization.AtPrime p)).2

/-- Fields, Noetherian complete local rings, the integers and Dedekind domains with a fraction field
of characteristic zero are excellent, and so are algebras of finite type over excellent rings. See
also [EGA, IV 7.8.6], [EGA, IV 6.12.6] and [SGA, 3 VIB 10.10]. -/
@[stacks 07QW, ega "IV 7.8.3" "(iii), part of (ii)"]
theorem isExcellent_of_standard_classes_and_finiteType :
    (∀ (K : Type u) [Field K], IsExcellent K) ∧
      (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
        [IsPrecomplete (IsLocalRing.maximalIdeal R) R], IsExcellent R) ∧
      IsExcellent ℤ ∧
      (∀ (R : Type u) [CommRing R] [IsDedekindDomain R] [CharZero (FractionRing R)],
        IsExcellent R) ∧
      (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
        [Algebra.FiniteType R S], IsExcellent R → IsExcellent S) := by
  obtain ⟨hJField, hJComplete, hJInt, _, _, hJDedekind, _⟩ :=
    isJ2_of_standard_classes_and_finiteType.{u, v}
  obtain ⟨hGField, hGComplete, hGInt, hGDedekind, _⟩ :=
    isGRing_basic_examples.{u, v}
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _
    exact ⟨⟨(hGField K).1, hGField K, hJField K⟩, isUniversallyCatenary_of_isRegularRing K⟩
  · intro R _ _ _ _
    exact ⟨⟨(hGComplete R).1, hGComplete R, hJComplete R⟩,
      isUniversallyCatenary_of_isPrecomplete_maximalIdeal R⟩
  · exact ⟨⟨hGInt.1, hGInt, hJInt⟩, isUniversallyCatenary_of_isRegularRing ℤ⟩
  · intro R _ _ _
    have : CharZero R := (algebraMap R (FractionRing R)).charZero
    exact ⟨⟨(hGDedekind R).1, hGDedekind R, hJDedekind R⟩,
      isUniversallyCatenary_of_isRegularRing R⟩
  · intro R S _ _ _ _ hR
    exact (isQuasiExcellent_and_isExcellent_of_essFiniteType
      (R := R) (S := S)).2 hR
