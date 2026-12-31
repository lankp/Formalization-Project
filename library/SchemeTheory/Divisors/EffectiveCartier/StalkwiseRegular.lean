/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/StalkwiseRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Azumaya.Basic
public import SchemeTheory.Divisors.EffectiveCartier.Sum
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary

/-!
# A stalkwise criterion for an effective Cartier divisor

Let `X` be a locally Noetherian scheme and `D ⊆ X` a closed subscheme whose defining ideal is
generated, in the local ring at every point of `D`, by a nonzerodivisor.  Then `D` is an
effective Cartier divisor.

## Main results

* `AlgebraicGeometry.isRegular_of_isLocalization_away`
* `AlgebraicGeometry.isEffectiveCartierDivisor_of_stalk_regular_principal`: a closed subscheme of a
  locally Noetherian scheme whose ideal is generated at every point of it by a nonzerodivisor of the
  local ring is an effective Cartier divisor

## References

* [Stacks Project, Tag 0AG8](https://stacks.math.columbia.edu/tag/0AG8)
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-- If the image of `a` in the localization of a Noetherian ring `A` at a prime `𝔭` is a
nonzerodivisor, then its image in `A[1/c]` is a nonzerodivisor for some `c ∉ 𝔭`. -/
theorem isRegular_of_isLocalization_away {A : Type*} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] (a : A)
    (ha : IsRegular (algebraMap A (Localization.AtPrime p) a)) :
    ∃ c : A, c ∉ p ∧ IsRegular (algebraMap A (Localization.Away c) a) := by
  by_cases hap : a ∈ p
  swap
  · exact ⟨a, hap,
      (IsLocalization.map_units (M := Submonoid.powers a) _ ⟨a, Submonoid.mem_powers a⟩).isRegular⟩
  have hmax : algebraMap A (Localization.AtPrime p) a ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hap
  have hweak : RingTheory.Sequence.IsWeaklyRegular (LocalizedModule p.primeCompl A)
      [algebraMap A (Localization.AtPrime p) a] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
    exact ⟨ha.left, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
  have hpreg : RingTheory.Sequence.IsRegular (LocalizedModule p.primeCompl A)
      [algebraMap A (Localization.AtPrime p) a] :=
    RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
      (L := LocalizedModule p.primeCompl A)
      (by rintro r hr; simp only [List.mem_singleton] at hr; exact hr ▸ hmax) hweak
  obtain ⟨c, hc, hreg⟩ := regular_sequence_localize_away_of_atPrime p [a] hpreg
  have hw : RingTheory.Sequence.IsWeaklyRegular (LocalizedModule (Submonoid.powers c) A)
      [algebraMap A (Localization.Away c) a] := by simpa using hreg.toIsWeaklyRegular
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hw
  exact ⟨c, hc, ⟨hw.1, fun x y hxy => hw.1 (by simpa [mul_comm] using hxy)⟩⟩

/-- A closed subscheme of a locally Noetherian scheme whose ideal is generated at every point of it
by a nonzerodivisor of the local ring is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_of_stalk_regular_principal {X : Scheme.{u}}
    [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hI : ∀ x : X, x ∈ I.support →
      ∃ f : X.presheaf.stalk x, IsRegular f ∧ IdealSheafData.stalk I x = Ideal.span {f}) :
    IsEffectiveCartierDivisor I := by
  refine isEffectiveCartierDivisor_of_forall_exists_affineOpen I fun x => ?_
  refine (em (x ∈ I.supportSet)).elim (fun hx => ?_)
    (exists_affineOpen_ideal_eq_span_of_notMem_support I x)
  have hxs : x ∈ I.support := Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp hx
  obtain ⟨U, hxU, g, hgenU⟩ := isLocallyPrincipal_of_stalk_isPrincipal I
    (fun y hy => ⟨(hI y hy).choose, (hI y hy).choose_spec.2⟩) x
  have _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  let _ := X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U.1)
  have _ : IsLocalization (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    U.2.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨f, hf, hIf⟩ := hI x hxs
  have hspan : Ideal.span {f} = Ideal.span {algebraMap Γ(X, U) (X.presheaf.stalk x) g} :=
    (hIf.symm.trans (AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ I x U hxU)).trans
      ((congrArg (Ideal.map _) hgenU).trans
        ((Ideal.map_span _ _).trans (congrArg Ideal.span (Set.image_singleton ..))))
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (hspan.le (Ideal.mem_span_singleton_self f))
  let p := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hatPrime : IsRegular (algebraMap Γ(X, U) (Localization.AtPrime p) g) := by
    rw [← (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (X.presheaf.stalk x)).symm.commutes g]
    exact isRegular_ringEquiv _ hf.of_mul_left
  obtain ⟨c, hc, haway⟩ := isRegular_of_isLocalization_away p g hatPrime
  have _ := U.2.isLocalization_basicOpen c
  refine ⟨X.basicOpen c, U.2.basicOpen c, (X.mem_basicOpen' c ⟨x, hxU⟩).2 <|
    IsLocalization.map_units (M := p.primeCompl) (X.presheaf.stalk x) ⟨c, hc⟩,
    (X.presheaf.map (homOfLE (X.basicOpen_le c)).op).hom g, ?_, ?_⟩
  · exact (IsLocalization.algEquiv (.powers c) (Localization.Away c)
      Γ(X, X.basicOpen c)).commutes g ▸ isRegular_ringEquiv _ haway
  · exact ideal_eq_span_res (X.affineBasicOpen_le (V := U) c) hgenU

end AlgebraicGeometry

end
