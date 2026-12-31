/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Preliminaries.CommutativeAlgebra.Nagata.JapaneseCriteria

/-!
# Universally Japanese and Nagata rings are local notions

## Main results

* `isUniversallyJapaneseRing_and_isNagataRing_of_localizationSpan`: if elements `g` generate the
  unit ideal of `R` and all `R_g` are universally Japanese, or Nagata, then so is `R`.

## References

* [Stacks Project, Tag 00EO](https://stacks.math.columbia.edu/tag/00EO)
* [Stacks Project, Tag 032V](https://stacks.math.columbia.edu/tag/032V)
-/

@[expose] public section

universe u

namespace DCAG.Nagata.PrincipalOpenDescent

/-- If `t` generates the unit ideal of `R` and `R_g` is Noetherian for each `g ∈ t`, then `R` is
Noetherian. -/
private theorem isNoetherianRing_of_localizationSpan {R : Type u} [CommRing R] (t : Set R)
    (ht : Ideal.span t = ⊤) (Rₚ : ∀ _ : t, Type u) [∀ g, CommRing (Rₚ g)]
    [∀ g, Algebra R (Rₚ g)] [∀ g, IsLocalization.Away g.val (Rₚ g)]
    (H : ∀ g, IsNoetherianRing (Rₚ g)) : IsNoetherianRing R := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  refine Ideal.fg_of_localizationSpan t ht fun g ↦ ?_
  have := H g
  have : IsNoetherianRing (Localization.Away g.val) :=
    isNoetherianRing_of_ringEquiv (Rₚ g)
      (IsLocalization.algEquiv (Submonoid.powers g.val) (Rₚ g)
        (Localization.Away g.val)).toRingEquiv
  exact (isNoetherianRing_iff_ideal_fg _).mp ‹_› _

/-- If `t` generates the unit ideal of `R`, then the nonzero images of its elements generate that of
`S`. -/
private theorem span_range_sdiff_singleton_zero_eq_top {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {t : Set R} (ht : Ideal.span t = ⊤) :
    Ideal.span (Set.range (fun g : t ↦ algebraMap R S g.val) \ {0}) = ⊤ := by
  have h : Ideal.span (Set.range (fun g : t ↦ algebraMap R S g.val) \ {0})
      = Ideal.span (Set.range (fun g : t ↦ algebraMap R S g.val)) :=
    Submodule.span_sdiff_singleton_zero ..
  rw [h, ← Set.image_eq_range, ← Ideal.map_span, ht, Ideal.map_top]

/-- Let `T` be a domain of finite type over `R` in which `g` is invertible. If `R_g` is universally
Japanese, then `T` is N-2. -/
private theorem isJapaneseRing_of_isUnit_of_finiteType {R Rₚ T : Type u} [CommRing R]
    [CommRing Rₚ] [CommRing T] [IsDomain T] [Algebra R Rₚ] [Algebra R T]
    [Algebra.FiniteType R T] (g : R) [IsLocalization.Away g Rₚ]
    (H : IsUniversallyJapaneseRing Rₚ) (hg : IsUnit (algebraMap R T g)) : IsJapaneseRing T := by
  let : Algebra Rₚ T := (IsLocalization.Away.lift (S := Rₚ) g hg).toAlgebra
  have : IsScalarTower R Rₚ T :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.Away.lift_eq _ hg r).symm
  have : Algebra.FiniteType Rₚ T := Algebra.FiniteType.of_restrictScalars_finiteType R Rₚ T
  exact H.japanese T

/-- The quotient of a localization away from `g` by the extension of an ideal `p` of `R` is the
localization of `R ⧸ p` away from the image of `g`. -/
private theorem isLocalizationAway_quotient {R Rₚ : Type u} [CommRing R] [CommRing Rₚ]
    [Algebra R Rₚ] (g : R) [IsLocalization.Away g Rₚ] (p : Ideal R) :
    IsLocalization.Away (algebraMap R (R ⧸ p) g) (Rₚ ⧸ Ideal.map (algebraMap R Rₚ) p) := by
  have hm : Algebra.algebraMapSubmonoid (R ⧸ p) (Submonoid.powers g)
      = Submonoid.powers (algebraMap R (R ⧸ p) g) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  change IsLocalization (Submonoid.powers (algebraMap R (R ⧸ p) g)) _
  rw [← hm]
  infer_instance

/-- A ring covered by universally Japanese principal opens is universally Japanese. -/
private theorem isUniversallyJapaneseRing_of_localizationSpan {R : Type u} [CommRing R]
    (t : Set R) (ht : Ideal.span t = ⊤) (Rₚ : ∀ _ : t, Type u) [∀ g, CommRing (Rₚ g)]
    [∀ g, Algebra R (Rₚ g)] [∀ g, IsLocalization.Away g.val (Rₚ g)]
    (H : ∀ g, IsUniversallyJapaneseRing (Rₚ g)) : IsUniversallyJapaneseRing R := by
  refine { japanese := fun S _ _ _ _ ↦ ?_ }
  have hdom : ∀ s : (Set.range (fun g : t ↦ algebraMap R S g.val) \ {0} : Set S),
      IsDomain (Localization.Away s.val) :=
    fun s ↦ IsLocalization.Away.isDomain _ (by simpa using s.2.2)
  refine (isN1_and_isJapaneseRing_of_localizationSpan _
    (span_range_sdiff_singleton_zero_eq_top ht) (Rₚ := fun s ↦ Localization.Away s.val)).2 ?_
  rintro ⟨s, ⟨g, rfl⟩, -⟩
  exact isJapaneseRing_of_isUnit_of_finiteType g.val (H g)
    (by rw [IsScalarTower.algebraMap_apply R S (Localization.Away (algebraMap R S g.val))]
        exact IsLocalization.Away.algebraMap_isUnit _)

/-- A ring covered by Nagata principal opens is a Nagata ring. -/
private theorem isNagataRing_of_localizationSpan {R : Type u} [CommRing R]
    (t : Set R) (ht : Ideal.span t = ⊤) (Rₚ : ∀ _ : t, Type u) [∀ g, CommRing (Rₚ g)]
    [∀ g, Algebra R (Rₚ g)] [∀ g, IsLocalization.Away g.val (Rₚ g)]
    (H : ∀ g, IsNagataRing (Rₚ g)) : IsNagataRing R := by
  refine ⟨isNoetherianRing_of_localizationSpan t ht Rₚ fun g ↦ (H g).1, fun p hp ↦ ?_⟩
  -- Every element of the cover of `R ⧸ p` is the image of an element of `t` outside `p`.
  have hpre : ∀ s : (Set.range (fun g : t ↦ algebraMap R (R ⧸ p) g.val) \ {0} : Set (R ⧸ p)),
      ∃ g : t, algebraMap R (R ⧸ p) g.val = s.val ∧ g.val ∉ p := by
    rintro ⟨s, ⟨g, rfl⟩, hs⟩
    exact ⟨g, rfl, fun hmem ↦ hs (by
      simpa [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] using hmem)⟩
  choose g hg hgp using hpre
  -- `p Rₚ (g s)` is prime, so `Rₚ (g s) ⧸ p Rₚ (g s)` is a domain, and it is the localization of
  -- `R ⧸ p` away from `s`.
  have hq : ∀ s, (Ideal.map (algebraMap R (Rₚ (g s))) p).IsPrime := fun s ↦
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (g s).val) _ p hp
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 (hgp s))
  have hloc : ∀ s, IsLocalization.Away s.val
      (Rₚ (g s) ⧸ Ideal.map (algebraMap R (Rₚ (g s))) p) := fun s ↦ by
    rw [← hg s]
    exact isLocalizationAway_quotient (g s).val p
  exact (isN1_and_isJapaneseRing_of_localizationSpan _
    (span_range_sdiff_singleton_zero_eq_top ht)
    (Rₚ := fun s ↦ Rₚ (g s) ⧸ Ideal.map (algebraMap R (Rₚ (g s))) p)).2 fun s ↦ (H (g s)).2 _

/-- Let `t` generate the unit ideal of `R`. If `R_g` is universally Japanese for each `g ∈ t`, then
so is `R`; the same holds for Nagata rings. -/
@[stacks 032V]
theorem _root_.isUniversallyJapaneseRing_and_isNagataRing_of_localizationSpan {R : Type u}
    [CommRing R] (t : Set R) (ht : Ideal.span t = ⊤) (Rₚ : ∀ _ : t, Type u)
    [∀ g, CommRing (Rₚ g)] [∀ g, Algebra R (Rₚ g)] [∀ g, IsLocalization.Away g.val (Rₚ g)] :
    ((∀ g, IsUniversallyJapaneseRing (Rₚ g)) → IsUniversallyJapaneseRing R) ∧
      ((∀ g, IsNagataRing (Rₚ g)) → IsNagataRing R) :=
  ⟨isUniversallyJapaneseRing_of_localizationSpan t ht Rₚ,
    isNagataRing_of_localizationSpan t ht Rₚ⟩

end DCAG.Nagata.PrincipalOpenDescent
