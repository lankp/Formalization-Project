/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChangeCurve.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.AlgebraicCurves.InseparableGenusChangeExample
public import SchemeTheory.ConstructionsOfSchemes.HomogeneousAwayMapCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.Limits.ProjGradedSurjection01N0
public import SchemeTheory.ConstructionsOfSchemes.ProjClosedImmersion.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.MapBaseChange
public import SchemeTheory.Divisors.ProjSaturation.IdealOfClosedSubscheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The curve `Proj k[T₀, T₁, T₂] ⧸ (T₁²T₀ - T₂³ + aT₀³)`

For a homogeneous ideal `I` of a graded algebra `𝒮` generated in degree one, `Proj (𝒮 ⧸ I)` is a
closed subscheme of `Proj 𝒮`.  A homogeneous element `b` is an equation of it if and only if on
every standard open `D₊(f)` some `f ^ k * b` lies in `I`.  Hence the homogeneous ideal of the plane
cubic defined by `F = T₁²T₀ - T₂³ + aT₀³` is `(F)`: if `F` divides `T₀ ^ p * b` and `T₁ ^ q * b`, it
divides `b`.  So the cubic is regular if `k` has characteristic three and `a` is not a cube
([Stacks, Tag 0CD1]).

## Main definitions

* `DCAG.ProjQuotientChartIdeal.projQuotientHom`: the morphism `Proj (𝒮 ⧸ I) ⟶ Proj 𝒮`.
* `DCAG.Curves.InseparableGenus.planeCubicCurve`,
  `DCAG.Curves.InseparableGenus.planeCubicEmbedding`: the plane cubic and its embedding.

## Main results

* `DCAG.Curves.InseparableGenus.idealOfClosedSubscheme_planeCubicEmbedding`: the homogeneous ideal
  of the plane cubic is `(F)`.
* `DCAG.Curves.InseparableGenus.isRegular_planeCubicCurve`: the plane cubic is regular.

## References

* [Stacks Project, Tag 0CD1](https://stacks.math.columbia.edu/tag/0CD1)
* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open AlgebraicGeometry.ProjectiveSpectrum.Proj (idealOfClosedSubscheme chartFraction
  mem_idealOfClosedSubscheme chartFraction_mem_ker_app_of_mem_idealOfClosedSubscheme
  mem_idealOfClosedSubscheme_of_forall_chartFraction_mem_ker)
open DCAG.RingTheory.HomogeneousQuotient (quotientGrading quotientMk)

universe u

namespace DCAG.ProjQuotientChartIdeal

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (𝒮 : ℕ → Submodule R S)
  [_root_.GradedAlgebra 𝒮] (I : HomogeneousIdeal 𝒮)

/-! ### `Proj` of a graded quotient as a closed subscheme -/

/-- The canonical morphism `Proj (𝒮 ⧸ I) ⟶ Proj 𝒮` for a homogeneous ideal `I`. -/
@[ega "II 2.9.2"]
def projQuotientHom : AlgebraicGeometry.Proj (quotientGrading 𝒮 I) ⟶ AlgebraicGeometry.Proj 𝒮 :=
  AlgebraicGeometry.Proj.map (quotientMk 𝒮 I) (irrelevant_le_map_quotientMk 𝒮 I)

/-- The morphism `Proj (𝒮 ⧸ I) ⟶ Proj 𝒮` is a closed immersion. -/
@[ega "II 2.9.2" "(i), special case"]
instance isClosedImmersion_projQuotientHom : IsClosedImmersion (projQuotientHom 𝒮 I) :=
  AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective _
    fun y ↦ Ideal.Quotient.mk_surjective y

/-- For `f` homogeneous of positive degree, the function `a / f ^ n` on `D₊(f)` vanishes on
`Proj (𝒮 ⧸ I)` if and only if `f ^ k * a ∈ I` for some `k`. -/
private theorem awayToSection_mem_ker_app_projQuotientHom_iff {m : ℕ} {f : S} (hf : f ∈ 𝒮 m)
    (hm : 0 < m) (n : ℕ) (a : S) (ha : a ∈ 𝒮 (n • m)) :
    (AlgebraicGeometry.Proj.awayToSection 𝒮 f).hom (Away.mk 𝒮 hf n a ha) ∈
        RingHom.ker ((projQuotientHom 𝒮 I).app (AlgebraicGeometry.Proj.basicOpen 𝒮 f)).hom ↔
      ∃ k : ℕ, f ^ k * a ∈ I.toIdeal := by
  rw [projQuotientHom, awayToSection_mem_ker_app_projMap_iff _ _ hf hm,
    DCAG.AlgebraicGeometry.HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff]
  exact exists_congr fun k ↦ Ideal.Quotient.eq_zero_iff_mem

/-- If `𝒮` is generated in degree one, the homogeneous elements of `I` are equations of the closed
subscheme `Proj (𝒮 ⧸ I)`. -/
private theorem mem_idealOfClosedSubscheme_projQuotientHom
    (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) {m : ℕ} (z : 𝒮 m)
    (hz : (z : S) ∈ I.toIdeal) :
    (z : S) ∈ idealOfClosedSubscheme 𝒮 (projQuotientHom 𝒮 I) := by
  have hz1 : (z : S) ∈ 𝒮 (m • 1) := by simp
  refine mem_idealOfClosedSubscheme_of_forall_chartFraction_mem_ker 𝒮 Nat.one_pos
    (fun g : 𝒮 1 ↦ (g : S)) (fun g ↦ g.2)
    (DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top 𝒮 hgen)
    (projQuotientHom 𝒮 I) (m := m) ⟨(z : S), hz1⟩ fun g ↦ ?_
  exact (awayToSection_mem_ker_app_projQuotientHom_iff 𝒮 I g.2 Nat.one_pos m (z : S) hz1).mpr
    ⟨0, by simpa using hz⟩

/-- Let `𝒮` be generated in degree one and `f ∈ 𝒮` of degree one.  For a homogeneous equation `b` of
`Proj (𝒮 ⧸ I)` there is `k` with `f ^ k * b ∈ I`. -/
private theorem exists_pow_mul_mem_of_mem_idealOfClosedSubscheme_projQuotientHom
    (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) {f : S} (hf : f ∈ 𝒮 1) {m : ℕ} (b : 𝒮 m)
    (hb : (b : S) ∈ idealOfClosedSubscheme 𝒮 (projQuotientHom 𝒮 I)) :
    ∃ k : ℕ, f ^ k * (b : S) ∈ I.toIdeal := by
  have inst : ∀ j : ℤ, DCAG.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒮).sheaf.obj
      (AlgebraicGeometry.Proj 𝒮).ringCatSheaf.property
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf 𝒮 j) :=
    AlgebraicGeometry.ProjectiveSpectrum.Proj.isInvertible_twistingSheaf 𝒮 hgen
  have hb1 : (b : S) ∈ 𝒮 (m • 1) := by simp
  exact (awayToSection_mem_ker_app_projQuotientHom_iff 𝒮 I hf Nat.one_pos m (b : S) hb1).mp
    (chartFraction_mem_ker_app_of_mem_idealOfClosedSubscheme 𝒮 hf Nat.one_pos
      (projQuotientHom 𝒮 I) m ⟨(b : S), hb1⟩ hb)

end DCAG.ProjQuotientChartIdeal

namespace DCAG.Curves.InseparableGenus

attribute [local instance] MvPolynomial.gradedAlgebra

open DCAG.ProjQuotientChartIdeal

/-! ### The homogeneous ideal of the cubic -/

/-- A polynomial that divides `T₀ ^ n * b` and `T₁ ^ m * b` divides `b`. -/
private theorem dvd_of_dvd_X_zero_pow_mul_of_dvd_X_one_pow_mul (k : Type u) [Field k]
    {b F : MvPolynomial (Fin 3) k} {n m : ℕ} (h0 : F ∣ MvPolynomial.X 0 ^ n * b)
    (h1 : F ∣ MvPolynomial.X 1 ^ m * b) : F ∣ b := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 3) k)
  have h : IsRelPrime (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) k)
      (MvPolynomial.X 1) :=
    MvPolynomial.X_prime.irreducible.isRelPrime_iff_not_dvd.mpr (by simp [MvPolynomial.X_dvd_X])
  exact ((h.pow (m := n) (n := m)) (gcd_dvd_left _ _) (gcd_dvd_right _ _)).dvd_mul_left.mp
    ((gcd_mul_right' b (MvPolynomial.X (0 : Fin 3) ^ n) (MvPolynomial.X 1 ^ m)).dvd_iff_dvd_right.mp
      (dvd_gcd h0 h1))

/-- The homogeneous ideal of `k[T₀, T₁, T₂]` generated by `T₁²T₀ - T₂³ + aT₀³`. -/
def planeCubicIdeal (k : Type u) [Field k] (a : k) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) k) :=
  ⟨Ideal.span {planeCubic k a},
    Ideal.homogeneous_span _ _ fun _ hx ↦ ⟨3, (Set.mem_singleton_iff.mp hx) ▸
      (MvPolynomial.mem_homogeneousSubmodule 3 _).2 (planeCubic_isHomogeneous k a)⟩⟩

/-- The ideal underlying `planeCubicIdeal k a` is generated by `planeCubic k a`. -/
@[simp] theorem toIdeal_planeCubicIdeal (k : Type u) [Field k] (a : k) :
    (planeCubicIdeal k a).toIdeal = Ideal.span {planeCubic k a} := rfl

/-- The ideal generated by `T₁²T₀ - T₂³ + aT₀³` is prime. -/
theorem isPrime_planeCubicIdeal (k : Type u) [Field k] (a : k) :
    (planeCubicIdeal k a).toIdeal.IsPrime := by
  rw [toIdeal_planeCubicIdeal, Ideal.span_singleton_prime (planeCubic_ne_zero k a)]
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp (planeCubic_irreducible k a)

/-- The polynomial `T₁²T₀ - T₂³ + aT₀³` does not divide `T₀`: the quotient would be a unit, but the
value of the first polynomial at `(0, 0, 1)` is `-1`. -/
private theorem planeCubic_notDvd_X_zero (k : Type u) [Field k] (a : k) :
    ¬ planeCubic k a ∣ MvPolynomial.X 0 := by
  intro hdvd
  obtain ⟨q, hq⟩ := ((planeCubic_irreducible k a).associated_of_dvd
    (MvPolynomial.X_prime (R := k) (i := 0)).irreducible hdvd).symm.dvd
  simpa [planeCubic] using
    congrArg (MvPolynomial.eval (fun i : Fin 3 ↦ if i = 2 then (1 : k) else 0)) hq

/-! ### The curve and its embedding -/

/-- The plane cubic `Proj (k[T₀, T₁, T₂] ⧸ (T₁²T₀ - T₂³ + aT₀³))` of [Stacks, Tag 0CD1].  An
abbreviation, so that the properties of `Proj` of a quotient of a graded ring apply. -/
abbrev planeCubicCurve (k : Type u) [Field k] (a : k) : Scheme.{u} :=
  AlgebraicGeometry.Proj
    (quotientGrading (MvPolynomial.homogeneousSubmodule (Fin 3) k) (planeCubicIdeal k a))

/-- The embedding of the plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` in `ℙ²_k`.  An abbreviation, so that
the properties of `projQuotientHom`, a closed immersion, apply. -/
abbrev planeCubicEmbedding (k : Type u) [Field k] (a : k) :
    planeCubicCurve k a ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) :=
  projQuotientHom (MvPolynomial.homogeneousSubmodule (Fin 3) k) (planeCubicIdeal k a)

/-- The plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` is not empty: the zero ideal of its homogeneous
coordinate ring is a point, as `T₀` is not zero there. -/
theorem nonempty_planeCubicCurve (k : Type u) [Field k] (a : k) :
    Nonempty (planeCubicCurve k a) := by
  have := isPrime_planeCubicIdeal k a
  have : IsDomain (MvPolynomial (Fin 3) k ⧸ (planeCubicIdeal k a).toIdeal) :=
    Ideal.Quotient.isDomain _
  refine ⟨⟨⊥, by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot, fun hle ↦ ?_⟩⟩
  have hmem : Ideal.Quotient.mk (planeCubicIdeal k a).toIdeal (MvPolynomial.X 0) ∈
      (⊥ : HomogeneousIdeal
        (quotientGrading (MvPolynomial.homogeneousSubmodule (Fin 3) k) (planeCubicIdeal k a))) :=
    hle (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
      (DCAG.RingTheory.HomogeneousQuotient.quotientGrading_mk_mem _ _
        (MvPolynomial.isHomogeneous_X k 0)))
  exact planeCubic_notDvd_X_zero k a (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp (HomogeneousIdeal.mem_iff.mpr hmem))))

/-- The homogeneous ideal of the plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` is generated by its
equation. -/
theorem idealOfClosedSubscheme_planeCubicEmbedding (k : Type u) [Field k] (a : k) :
    idealOfClosedSubscheme (MvPolynomial.homogeneousSubmodule (Fin 3) k)
        (planeCubicEmbedding k a) =
      Ideal.span {planeCubic k a} := by
  have hgen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 3) k
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rintro - ⟨n, b, rfl, hzero⟩
    have hb : (b : MvPolynomial (Fin 3) k) ∈
        idealOfClosedSubscheme (MvPolynomial.homogeneousSubmodule (Fin 3) k)
          (planeCubicEmbedding k a) :=
      mem_idealOfClosedSubscheme _ _ n b hzero
    have hdvd := fun j : Fin 3 ↦ (exists_pow_mul_mem_of_mem_idealOfClosedSubscheme_projQuotientHom
      _ (planeCubicIdeal k a) hgen (MvPolynomial.isHomogeneous_X k j) b hb).imp
      fun _ ↦ Ideal.mem_span_singleton.mp
    obtain ⟨p, hp⟩ := hdvd 0
    obtain ⟨q, hq⟩ := hdvd 1
    exact Ideal.mem_span_singleton.mpr
      (dvd_of_dvd_X_zero_pow_mul_of_dvd_X_one_pow_mul k hp hq)
  · exact mem_idealOfClosedSubscheme_projQuotientHom _ (planeCubicIdeal k a) hgen
      (⟨planeCubic k a, (MvPolynomial.mem_homogeneousSubmodule 3 _).2
        (planeCubic_isHomogeneous k a)⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) k 3)
      (Ideal.mem_span_singleton_self _)

/-- The plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` over a field of characteristic three is regular if `a`
is not a cube ([Stacks, Tag 0CD1]). -/
theorem isRegular_planeCubicCurve (k : Type u) [Field k] [ExpChar k 3] (a : k)
    (ha : ∀ b : k, b ^ 3 ≠ a) :
    IsRegular (planeCubicCurve k a) :=
  isRegular_of_idealOfClosedSubscheme_eq_span a ha (planeCubicEmbedding k a)
    (idealOfClosedSubscheme_planeCubicEmbedding k a)

end DCAG.Curves.InseparableGenus

end
