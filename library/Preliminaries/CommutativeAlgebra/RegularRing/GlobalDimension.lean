/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularRing/GlobalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.GlobalDimension.Localization
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.GlobalDimension
public import Preliminaries.SetTheory.ENat.WithBotNatCast

/-!
# Regular rings and global dimension

## Main results

* `isRegularRing_tfae`: a Noetherian ring has global dimension `n` if and only if it is regular of
  dimension `n`.
* `IsLocalRing.isRegularRing_tfae`: a Noetherian local ring is regular if and only if its global
  dimension is finite, if and only if all its localizations at primes are regular.

## References

* [Stacks Project, Tag 00O8](https://stacks.math.columbia.edu/tag/00O8)
* [Stacks Project, Tag 00O9](https://stacks.math.columbia.edu/tag/00O9)
* [Stacks Project, Tag 00OC](https://stacks.math.columbia.edu/tag/00OC)
* [Stacks Project, Tag 00OD](https://stacks.math.columbia.edu/tag/00OD)
* [Stacks Project, Tag 00OE](https://stacks.math.columbia.edu/tag/00OE)
* [Stacks Project, Tag 0AFS](https://stacks.math.columbia.edu/tag/0AFS)
-/

@[expose] public section

universe v

universe u

open CategoryTheory

namespace DCAG.RegularRing.GlobalDimension

/-- If `y ≠ ⊥` in `WithBot ℕ∞` and every natural number that bounds `y` bounds `x`, then `x ≤ y`. -/
private lemma le_of_forall_natCast_le {x y : WithBot ℕ∞} (hy : y ≠ ⊥)
    (h : ∀ m : ℕ, y ≤ (m : WithBot ℕ∞) → x ≤ (m : WithBot ℕ∞)) : x ≤ y := by
  induction y with
  | bot => exact absurd rfl hy
  | coe a =>
    induction a with
    | top => exact le_top
    | coe k => exact h k le_rfl

/-- The Krull dimension of `R_𝔭` is the height of `𝔭`. -/
private lemma ringKrullDim_atPrime {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    ringKrullDim (Localization.AtPrime p) = (p.height : WithBot ℕ∞) :=
  IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)

/-- The Krull dimension of `R_𝔭` is at most that of `R`. -/
private lemma ringKrullDim_atPrime_le {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim R :=
  (ringKrullDim_atPrime p).trans_le Ideal.height_le_ringKrullDim_of_isPrime

/-- A bound for the Krull dimensions of all `R_𝔭` is a bound for that of `R`. -/
private lemma ringKrullDim_le_of_forall_ringKrullDim_atPrime_le {R : Type u} [CommRing R]
    {x : WithBot ℕ∞}
    (h : ∀ p : Ideal R, ∀ _ : p.IsPrime, ringKrullDim (Localization.AtPrime p) ≤ x) :
    ringKrullDim R ≤ x :=
  (ringKrullDim_le_iff_height_le x).mpr fun p hp ↦
    (ringKrullDim_atPrime p).symm.trans_le (h p hp)

/-- A ring of finite Krull dimension has the same dimension as its localization at some maximal
ideal. -/
private lemma exists_isMaximal_ringKrullDim_atPrime_eq (R : Type u) [CommRing R]
    [FiniteRingKrullDim R] :
    ∃ 𝔪 : Ideal R, ∃ _ : 𝔪.IsMaximal,
      ringKrullDim (Localization.AtPrime 𝔪) = ringKrullDim R := by
  obtain ⟨𝔪, h𝔪, hh⟩ := Ideal.exists_isMaximal_height (R := R)
  exact ⟨𝔪, h𝔪, (ringKrullDim_atPrime 𝔪).trans hh⟩

/-- The supremum of the projective dimensions of the objects of an abelian category is `≤ n` if and
only if every object has projective dimension `≤ n`. -/
private lemma iSup_projectiveDimension_le_natCast_iff {C : Type*} [Category C] [Abelian C]
    (n : ℕ) : (⨆ X : C, projectiveDimension X) ≤ (n : WithBot ℕ∞) ↔
      ∀ X : C, HasProjectiveDimensionLE X n :=
  ⟨fun h X ↦ (projectiveDimension_le_iff X n).mp ((le_iSup _ X).trans h),
    fun h ↦ iSup_le fun X ↦ (projectiveDimension_le_iff X n).mpr (h X)⟩

/-- The global dimension of a ring is `⊥` if and only if the ring is zero. -/
private lemma iSup_projectiveDimension_eq_bot_iff_subsingleton (R : Type u) [CommRing R] :
    (⨆ M : ModuleCat.{u} R, projectiveDimension M) = ⊥ ↔ Subsingleton R := by
  simp only [iSup_eq_bot, projectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h ↦ h (ModuleCat.of R R), fun _ M ↦ Module.subsingleton R M⟩

/-- The global dimension of a localization of `R` is at most that of `R`. See also
[EGA, 0 17.2.10]. -/
private lemma iSup_projectiveDimension_localization_le {R : Type u} [CommRing R] [Small.{v} R]
    (S : Submonoid R) :
    (⨆ X : ModuleCat.{v} (Localization S), projectiveDimension X) ≤
      ⨆ M : ModuleCat.{v} R, projectiveDimension M := by
  have : Small.{v} (Localization S) := small_of_surjective Localization.mkHom_surjective
  refine iSup_le fun X ↦ ?_
  let _ : Module R (X : Type v) := Module.compHom (X : Type v) (algebraMap R (Localization S))
  have : IsScalarTower R (Localization S) (X : Type v) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsLocalizedModule S (LinearMap.id : (X : Type v) →ₗ[R] (X : Type v)) :=
    isLocalizedModule_id S (X : Type v) (Localization S)
  set M := ModuleCat.of R (X : Type v)
  calc projectiveDimension X
      = projectiveDimension (M.localizedModule S) :=
        (ModuleCat.projectiveDimension_eq_of_linearEquiv
          (LinearEquiv.extendScalarsOfIsLocalization S (Localization S)
            (IsLocalizedModule.linearEquiv S (M.localizedModuleMkLinearMap S)
              (LinearMap.id : (X : Type v) →ₗ[R] (X : Type v))))).symm
    _ ≤ projectiveDimension M :=
        ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule S M
    _ ≤ _ := le_iSup _ M

/-- A Noetherian local ring has global dimension `≤ m` if and only if it is regular of Krull
dimension `≤ m`. See also [EGA, III 6.5.5]. -/
private lemma iSup_projectiveDimension_le_natCast_iff_isRegularLocalRing (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] (m : ℕ) :
    (⨆ M : ModuleCat.{u} A, projectiveDimension M) ≤ (m : WithBot ℕ∞) ↔
      IsRegularLocalRing A ∧ ringKrullDim A ≤ (m : WithBot ℕ∞) := by
  have key := (isRegularLocalRing_tfae (R := A)).out 3 4
  refine ⟨fun h ↦ ?_, fun ⟨hreg, hd⟩ ↦ by rw [key.mp hreg]; exact hd⟩
  have hreg := ((isRegularLocalRing_tfae (R := A)).out 2 3).mp
    (ne_top_of_le_ne_top (natCast_ne_top_withBot m) h)
  exact ⟨hreg, by rw [← key.mp hreg]; exact h⟩

/-- A Noetherian ring has global dimension `≤ m` if and only if all its localizations at maximal
ideals are regular local rings of Krull dimension `≤ m`. -/
private lemma iSup_projectiveDimension_le_natCast_iff_forall_isMaximal {R : Type u} [CommRing R]
    [IsNoetherianRing R] (m : ℕ) :
    (⨆ M : ModuleCat.{u} R, projectiveDimension M) ≤ (m : WithBot ℕ∞) ↔
      ∀ 𝔪 : Ideal R, ∀ _ : 𝔪.IsMaximal, IsRegularLocalRing (Localization.AtPrime 𝔪) ∧
        ringKrullDim (Localization.AtPrime 𝔪) ≤ (m : WithBot ℕ∞) := by
  rw [iSup_projectiveDimension_le_natCast_iff,
    Ring.forall_hasProjectiveDimensionLE_iff_forall_isLocalization_maximal m
      (fun 𝔪 _ ↦ Localization.AtPrime 𝔪)]
  exact ⟨fun h 𝔪 _ ↦ (iSup_projectiveDimension_le_natCast_iff_isRegularLocalRing _ m).mp
      ((iSup_projectiveDimension_le_natCast_iff m).mpr (h 𝔪)),
    fun h 𝔪 h𝔪 ↦ (iSup_projectiveDimension_le_natCast_iff m).mp
      ((iSup_projectiveDimension_le_natCast_iff_isRegularLocalRing _ m).mpr (h 𝔪 h𝔪))⟩

/-- The localizations of a regular ring at primes are regular local rings of at most its Krull
dimension. -/
private lemma isRegularLocalRing_atPrime_and_ringKrullDim_le {R : Type u} [CommRing R]
    {x : WithBot ℕ∞} (hreg : IsRegularRing R) (hdim : ringKrullDim R ≤ x) (p : Ideal R)
    [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) ≤ x :=
  ⟨hreg.isRegularLocalRing_localization p, (ringKrullDim_atPrime_le p).trans hdim⟩

/-- A Noetherian ring has global dimension `≤ m` if and only if it is regular of Krull dimension
`≤ m`. See also [EGA, III 6.5.5]. -/
private lemma iSup_projectiveDimension_le_natCast_iff_isRegularRing (R : Type u) [CommRing R]
    [IsNoetherianRing R] (m : ℕ) :
    (⨆ M : ModuleCat.{u} R, projectiveDimension M) ≤ (m : WithBot ℕ∞) ↔
      IsRegularRing R ∧ ringKrullDim R ≤ (m : WithBot ℕ∞) := by
  refine ⟨fun h ↦ ?_, fun ⟨hreg, hdim⟩ ↦
    (iSup_projectiveDimension_le_natCast_iff_forall_isMaximal m).mpr fun 𝔪 _ ↦
      isRegularLocalRing_atPrime_and_ringKrullDim_le hreg hdim 𝔪⟩
  have hp : ∀ p : Ideal R, ∀ _ : p.IsPrime, IsRegularLocalRing (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) ≤ (m : WithBot ℕ∞) := fun p hp ↦
    (iSup_projectiveDimension_le_natCast_iff_isRegularLocalRing _ m).mp
      ((iSup_projectiveDimension_localization_le p.primeCompl).trans h)
  exact ⟨isRegularRing_iff.mpr fun p _ ↦ (hp p ‹_›).1,
    ringKrullDim_le_of_forall_ringKrullDim_atPrime_le fun p h ↦ (hp p h).2⟩

/-- The global dimension of a nonzero regular ring is its Krull dimension. -/
private lemma iSup_projectiveDimension_eq_ringKrullDim (R : Type u) [CommRing R] [Nontrivial R]
    [IsNoetherianRing R] (hreg : IsRegularRing R) :
    (⨆ M : ModuleCat.{u} R, projectiveDimension M) = ringKrullDim R :=
  le_antisymm
    (le_of_forall_natCast_le
      (fun h ↦ not_subsingleton R (ringKrullDim_eq_bot_iff_subsingleton.mp h))
      fun m hm ↦ (iSup_projectiveDimension_le_natCast_iff_isRegularRing R m).mpr ⟨hreg, hm⟩)
    (le_of_forall_natCast_le
      (fun h ↦ not_subsingleton R ((iSup_projectiveDimension_eq_bot_iff_subsingleton R).mp h))
      fun m hm ↦ ((iSup_projectiveDimension_le_natCast_iff_isRegularRing R m).mp hm).2)

/-- A nonzero Noetherian ring has global dimension `n` if and only if it is regular of Krull
dimension `n`. -/
private lemma iSup_projectiveDimension_eq_natCast_iff_isRegularRing (R : Type u) [CommRing R]
    [Nontrivial R] [IsNoetherianRing R] (n : ℕ) :
    (⨆ M : ModuleCat.{u} R, projectiveDimension M) = (n : WithBot ℕ∞) ↔
      IsRegularRing R ∧ ringKrullDim R = (n : WithBot ℕ∞) := by
  refine ⟨fun h ↦ ?_, fun ⟨hreg, hdim⟩ ↦
    (iSup_projectiveDimension_eq_ringKrullDim R hreg).trans hdim⟩
  have hreg := ((iSup_projectiveDimension_le_natCast_iff_isRegularRing R n).mp h.le).1
  exact ⟨hreg, (iSup_projectiveDimension_eq_ringKrullDim R hreg).symm.trans h⟩

/-- A regular ring of Krull dimension `n` has regular localizations of dimension `≤ n` at all
primes, and of dimension `n` at some maximal ideal. -/
private lemma forall_isRegularLocalRing_atPrime_and_exists_isMaximal {R : Type u} [CommRing R]
    {n : ℕ} (hreg : IsRegularRing R) (hdim : ringKrullDim R = (n : WithBot ℕ∞)) :
    (∀ 𝔭 : Ideal R, ∀ _ : 𝔭.IsPrime, IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
        ringKrullDim (Localization.AtPrime 𝔭) ≤ (n : WithBot ℕ∞)) ∧
      ∃ 𝔪 : Ideal R, ∃ _ : 𝔪.IsMaximal,
        ringKrullDim (Localization.AtPrime 𝔪) = (n : WithBot ℕ∞) := by
  have : FiniteRingKrullDim R := finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨by rw [hdim]; simp, by rw [hdim]; exact natCast_ne_top_withBot n⟩
  obtain ⟨𝔪, h𝔪, hh⟩ := exists_isMaximal_ringKrullDim_atPrime_eq R
  exact ⟨fun 𝔭 _ ↦ isRegularLocalRing_atPrime_and_ringKrullDim_le hreg hdim.le 𝔭,
    𝔪, h𝔪, hh.trans hdim⟩

/-- If all localizations of a Noetherian ring at maximal ideals are regular of dimension `≤ n` and
the localization at some prime has dimension `n`, then the ring is regular of Krull dimension
`n`. -/
private lemma isRegularRing_and_ringKrullDim_eq_of_forall_isMaximal {R : Type u} [CommRing R]
    [IsNoetherianRing R] {n : ℕ}
    (hall : ∀ 𝔪 : Ideal R, ∀ _ : 𝔪.IsMaximal, IsRegularLocalRing (Localization.AtPrime 𝔪) ∧
      ringKrullDim (Localization.AtPrime 𝔪) ≤ (n : WithBot ℕ∞))
    (𝔭 : Ideal R) [𝔭.IsPrime]
    (hh : ringKrullDim (Localization.AtPrime 𝔭) = (n : WithBot ℕ∞)) :
    IsRegularRing R ∧ ringKrullDim R = (n : WithBot ℕ∞) :=
  have h := (iSup_projectiveDimension_le_natCast_iff_isRegularRing R n).mp
    ((iSup_projectiveDimension_le_natCast_iff_forall_isMaximal n).mpr hall)
  ⟨h.1, le_antisymm h.2 (hh.symm.trans_le (ringKrullDim_atPrime_le 𝔭))⟩

open CategoryTheory in
/-- For a Noetherian ring `R` and `n : ℕ` the following are equivalent: the global dimension of `R`
is `n`; `R` is regular of Krull dimension `n`; the localizations `R_𝔪` at the maximal ideals are
regular of dimension `≤ n`, with equality for some `𝔪`; the same for the localizations at all
primes. -/
@[stacks 00OE]
theorem _root_.isRegularRing_tfae {R : Type u} [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    List.TFAE
      [(⨆ M : ModuleCat.{u} R, projectiveDimension M) = (n : WithBot ℕ∞),
       IsRegularRing R ∧ ringKrullDim R = (n : WithBot ℕ∞),
       (∀ 𝔪 : Ideal R, ∀ _ : 𝔪.IsMaximal, IsRegularLocalRing (Localization.AtPrime 𝔪) ∧
            ringKrullDim (Localization.AtPrime 𝔪) ≤ (n : WithBot ℕ∞)) ∧
         ∃ 𝔪 : Ideal R, ∃ _ : 𝔪.IsMaximal,
           ringKrullDim (Localization.AtPrime 𝔪) = (n : WithBot ℕ∞),
       (∀ 𝔭 : Ideal R, ∀ _ : 𝔭.IsPrime, IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
            ringKrullDim (Localization.AtPrime 𝔭) ≤ (n : WithBot ℕ∞)) ∧
         ∃ 𝔭 : Ideal R, ∃ _ : 𝔭.IsPrime,
           ringKrullDim (Localization.AtPrime 𝔭) = (n : WithBot ℕ∞)] := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have hprime : ∀ 𝔭 : Ideal R, ¬ 𝔭.IsPrime := fun 𝔭 h𝔭 ↦ h𝔭.ne_top (Subsingleton.elim 𝔭 ⊤)
    refine List.tfae_of_forall (b := False) fun a ha ↦ iff_false_intro ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rw [(iSup_projectiveDimension_eq_bot_iff_subsingleton R).mpr ‹_›]; simp
    · rw [ringKrullDim_eq_bot_iff_subsingleton.mpr ‹_›]; simp
    · exact fun ⟨_, 𝔪, h𝔪, _⟩ ↦ hprime 𝔪 h𝔪.isPrime
    · exact fun ⟨_, 𝔭, h𝔭, _⟩ ↦ hprime 𝔭 h𝔭
  · tfae_have 1 ↔ 2 := iSup_projectiveDimension_eq_natCast_iff_isRegularRing R n
    tfae_have 2 → 3 := fun ⟨hreg, hdim⟩ ↦
      have ⟨hall, hex⟩ := forall_isRegularLocalRing_atPrime_and_exists_isMaximal hreg hdim
      ⟨fun 𝔪 h𝔪 ↦ hall 𝔪 h𝔪.isPrime, hex⟩
    tfae_have 2 → 4 := fun ⟨hreg, hdim⟩ ↦
      have ⟨hall, 𝔪, h𝔪, hh⟩ := forall_isRegularLocalRing_atPrime_and_exists_isMaximal hreg hdim
      ⟨hall, 𝔪, h𝔪.isPrime, hh⟩
    tfae_have 3 → 2 := fun ⟨hall, 𝔪, h𝔪, hh⟩ ↦
      isRegularRing_and_ringKrullDim_eq_of_forall_isMaximal hall 𝔪 hh
    tfae_have 4 → 2 := fun ⟨hall, 𝔭, h𝔭, hh⟩ ↦
      isRegularRing_and_ringKrullDim_eq_of_forall_isMaximal (fun 𝔪 h𝔪 ↦ hall 𝔪 h𝔪.isPrime) 𝔭 hh
    tfae_finish

open CategoryTheory in
/-- For a Noetherian local ring `R` the following are equivalent: `R` is a regular local ring; `R`
has finite global dimension; `R` is a regular ring. See also [EGA, 0 17.3.1]. -/
@[stacks 0AFS]
theorem _root_.IsLocalRing.isRegularRing_tfae {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    List.TFAE
      [IsRegularLocalRing R,
       (⨆ M : ModuleCat.{u} R, projectiveDimension M) ≠ ⊤,
       IsRegularRing R] := by
  tfae_have 1 ↔ 2 := (isRegularLocalRing_tfae (R := R)).out 3 2
  tfae_have 2 → 3 := fun h ↦ isRegularRing_iff.mpr fun p _ ↦ by
    have : IsNoetherianRing (Localization.AtPrime p) :=
      IsLocalization.isNoetherianRing p.primeCompl _ ‹_›
    exact ((isRegularLocalRing_tfae (R := Localization.AtPrime p)).out 2 3).mp
      (ne_top_of_le_ne_top h (iSup_projectiveDimension_localization_le p.primeCompl))
  tfae_have 3 → 1 := fun _ ↦ IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  tfae_finish

end DCAG.RegularRing.GlobalDimension
