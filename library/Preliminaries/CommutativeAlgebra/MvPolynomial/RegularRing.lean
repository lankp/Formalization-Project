/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MvPolynomial/RegularRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.MaximalIdeal
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension

/-!
# Polynomial rings over a field are regular

## Main results

* `MvPolynomial.isRegularRing_and_iSup_projectiveDimension_eq`: `k[x_1, …, x_n]` is regular of
  global dimension `n`, and its localizations at maximal ideals are regular of dimension `n`.

## References

* [Stacks Project, Tag 00OQ](https://stacks.math.columbia.edu/tag/00OQ)
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace DCAG.PolynomialRing.GlobalDimension

/-- A localization of a polynomial ring in finitely many variables over a field at a maximal ideal
is regular of dimension the number of variables. -/
private theorem isRegularLocalRing_and_ringKrullDim_eq_of_isLocalization_atPrime
    {k : Type u} [Field k] {ι : Type v} [Finite ι] (𝔪 : Ideal (MvPolynomial ι k)) [𝔪.IsMaximal]
    (A : Type w) [CommRing A] [Algebra (MvPolynomial ι k) A] [IsLocalization.AtPrime A 𝔪] :
    IsRegularLocalRing A ∧ ringKrullDim A = (Nat.card ι : WithBot ℕ∞) :=
  have E : MvPolynomial (Fin (Nat.card ι)) k ≃+* MvPolynomial ι k :=
    (MvPolynomial.renameEquiv k (Finite.equivFin ι).symm).toRingEquiv
  have hm : (𝔪.comap E).IsMaximal := inferInstance
  have : (𝔪.comap E).IsPrime := hm.isPrime
  have e := IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (𝔪.comap E)) A E (E.map_primeCompl_comap_eq 𝔪)
  have : IsRegularLocalRing (Localization.AtPrime (𝔪.comap E)) :=
    isRegularLocalRing_localization_atPrime (Nat.card ι) (𝔪.comap E) hm
  ⟨.of_ringEquiv e,
    (ringKrullDim_eq_of_ringEquiv e).symm.trans
      (ringKrullDim_localization_atPrime_eq (Nat.card ι) (𝔪.comap E) hm)⟩

/-- A Noetherian ring whose localizations at all maximal ideals are regular of dimension `n` is
regular of global dimension `n`. See also [EGA, III 6.5.5]. -/
private theorem isRegularRing_and_iSup_projectiveDimension_eq_of_forall_isMaximal
    {R : Type u} [CommRing R] [Nontrivial R] [IsNoetherianRing R] (n : ℕ)
    (h : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsRegularLocalRing (Localization.AtPrime 𝔪) ∧
      ringKrullDim (Localization.AtPrime 𝔪) = (n : WithBot ℕ∞)) :
    IsRegularRing R ∧ (⨆ M : ModuleCat.{u} R, projectiveDimension M) = (n : WithBot ℕ∞) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  have h3 : (∀ 𝔫 : Ideal R, ∀ _ : 𝔫.IsMaximal, IsRegularLocalRing (Localization.AtPrime 𝔫) ∧
        ringKrullDim (Localization.AtPrime 𝔫) ≤ (n : WithBot ℕ∞)) ∧
      ∃ 𝔫 : Ideal R, ∃ _ : 𝔫.IsMaximal,
        ringKrullDim (Localization.AtPrime 𝔫) = (n : WithBot ℕ∞) :=
    ⟨fun 𝔫 _ ↦ ⟨(h 𝔫).1, (h 𝔫).2.le⟩, 𝔪, h𝔪, (h 𝔪).2⟩
  have tfae := isRegularRing_tfae (R := R) n
  have h2 := (tfae.out 3 2).mp h3
  exact ⟨h2.1, (tfae.out 3 1).mp h3⟩

open CategoryTheory in
/-- A polynomial ring in `n` variables over a field is regular of global dimension `n`, and its
localizations at maximal ideals are regular of dimension `n`. See also [SGA, 6 VI 1.5.2]. -/
@[stacks 00OQ]
theorem
    _root_.MvPolynomial.isRegularRing_and_iSup_projectiveDimension_eq
    (k : Type u) [Field k] (ι : Type v) [Finite ι] :
    IsRegularRing (MvPolynomial ι k) ∧
      (⨆ M : ModuleCat.{max u v} (MvPolynomial ι k), projectiveDimension M) =
        (Nat.card ι : WithBot ℕ∞) ∧
      ∀ (𝔪 : Ideal (MvPolynomial ι k)) [𝔪.IsMaximal] (A : Type w) [CommRing A]
          [Algebra (MvPolynomial ι k) A] [IsLocalization.AtPrime A 𝔪],
        IsRegularLocalRing A ∧ ringKrullDim A = (Nat.card ι : WithBot ℕ∞) :=
  have h := isRegularRing_and_iSup_projectiveDimension_eq_of_forall_isMaximal
    (R := MvPolynomial ι k) (Nat.card ι)
    fun 𝔪 ↦ isRegularLocalRing_and_ringKrullDim_eq_of_isLocalization_atPrime 𝔪 _
  ⟨h.1, h.2, fun 𝔪 _ A _ _ _ ↦
    isRegularLocalRing_and_ringKrullDim_eq_of_isLocalization_atPrime 𝔪 A⟩

end DCAG.PolynomialRing.GlobalDimension
