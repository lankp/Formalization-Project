/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/NoetherianRing/PowerSeriesSurjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.LinearCombination.Lemmas
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The adic completion of a Noetherian ring

## Main results

* `AdicCompletion.isNoetherianRing`: the completion of a Noetherian ring along an ideal is
  Noetherian.

## References

* [Stacks Project, Tag 0316](https://stacks.math.columbia.edu/tag/0316)
-/

@[expose] public section

open AdicCompletion MvPolynomial

namespace DCAG.AdicCompletion.NoetherianRing

/-- A ring map `f : A →+* B` carrying an ideal `J` of `A` into an ideal `I` of `B` induces a
ring map on the adic completions, compatible with the maps from `A` and from `B`. -/
@[sga "1 IV 5.8" "partial"]
private theorem exists_ringHom_adicCompletion {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (J : Ideal A) (I : Ideal B) (hf : J.map f ≤ I) :
    ∃ Φ : AdicCompletion J A →+* AdicCompletion I B,
      Φ.comp (algebraMap A (AdicCompletion J A))
        = (algebraMap B (AdicCompletion I B)).comp f := by
  have hle : ∀ n : ℕ, J ^ n ≤ (I ^ n).comap f := fun n =>
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n)
  refine ⟨AdicCompletion.liftRingHom I
    (fun n => (Ideal.quotientMap _ f (hle n)).comp (evalₐ J n).toRingHom)
    (fun {m n} hmn => by
      rw [← RingHom.comp_assoc, Ideal.Quotient.factorPow_comp_quotientMap f J I hmn (hle n) (hle m),
        RingHom.comp_assoc]
      congr 1
      ext x
      exact factorPow_evalₐ _ hmn x), RingHom.ext fun a => AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [RingHom.comp_apply, AdicCompletion.evalₐ_liftRingHom]
  simp [AdicCompletion.algebraMap_apply]

/-- Every element of `R^∧` is congruent to an element of `R` modulo `I R^∧`: the surjectivity
half of the isomorphism `R^∧ ⧸ I R^∧ ≅ R ⧸ I`, for `I` finitely generated. -/
private theorem surjective_mk_map_comp_algebraMap {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I.FG) :
    Function.Surjective ((Ideal.Quotient.mk (I.map (algebraMap R (AdicCompletion I R)))).comp
      (algebraMap R (AdicCompletion I R))) := by
  intro z
  obtain ⟨z₀, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := I) (evalOneₐ I z₀)
  refine ⟨r, ?_⟩
  rw [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    ← ker_evalOneₐ_eq_map I hI, RingHom.mem_ker, map_sub, sub_eq_zero]
  simpa using hr

/-- The completion of a surjection is a surjection: a ring map on the adic completions that is
compatible with a surjective ring map `f : A →+* B` is itself surjective, provided the ideal
downstairs is finitely generated and the one upstairs is its image. -/
private theorem surjective_of_comp_algebraMap_eq {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Surjective f) {J : Ideal A} (hJ : J.FG) {I : Ideal B}
    (hI : J.map f = I) {Φ : AdicCompletion J A →+* AdicCompletion I B}
    (hΦ : Φ.comp (algebraMap A (AdicCompletion J A))
      = (algebraMap B (AdicCompletion I B)).comp f) :
    Function.Surjective Φ := by
  subst hI
  set K : Ideal (AdicCompletion J A) := J.map (algebraMap A (AdicCompletion J A)) with hK
  have hmap : K.map Φ = (J.map f).map (algebraMap B (AdicCompletion (J.map f) B)) := by
    rw [hK, Ideal.map_map, hΦ, ← Ideal.map_map]
  have : IsPrecomplete K (AdicCompletion J A) :=
    (AdicCompletion.isAdicComplete_self J hJ).toIsPrecomplete
  have : IsHausdorff (K.map Φ) (AdicCompletion (J.map f) B) := by
    rw [hmap]
    exact (AdicCompletion.isAdicComplete_self _ (hJ.map f)).toIsHausdorff
  refine surjective_of_mk_map_comp_surjective (I := K) Φ ?_
  rw [hmap]
  intro z
  obtain ⟨b, hb⟩ := surjective_mk_map_comp_algebraMap (hJ.map f) z
  obtain ⟨a, rfl⟩ := hf b
  have h : Φ (algebraMap A (AdicCompletion J A) a)
      = algebraMap B (AdicCompletion (J.map f) B) (f a) := congr($hΦ a)
  exact ⟨algebraMap A (AdicCompletion J A) a, by simpa [h] using hb⟩

/-- The source's map `R⟦x_i⟧ → R^∧`, `x_i ↦ g i`, for a finite family `g` generating the ideal
`I` along which the completion is taken; it is a surjective ring map. -/
private theorem exists_surjective_ringHom_mvPowerSeries {R : Type*} [CommRing R] {ι : Type*}
    [Finite ι] (g : ι → R) {I : Ideal R} (hI : Ideal.span (Set.range g) = I) :
    ∃ Φ : MvPowerSeries ι R →+* AdicCompletion I R, Function.Surjective Φ := by
  have hmap : Ideal.map (eval g) (idealOfVars ι R) = I := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    simpa [Function.comp_def] using hI
  obtain ⟨Ψ, hΨ⟩ := exists_ringHom_adicCompletion (eval g) (idealOfVars ι R) I hmap.le
  exact ⟨Ψ.comp (MvPowerSeries.toAdicCompletionAlgEquiv ι R).toRingEquiv.toRingHom,
    (surjective_of_comp_algebraMap_eq (fun r => ⟨C r, eval_C _⟩) (idealOfVars_fg ι R) hmap
      hΨ).comp (MvPowerSeries.toAdicCompletionAlgEquiv ι R).surjective⟩

/-- **Stacks 0316.** Let `R` be a Noetherian ring and let `I` be an ideal of `R`. The completion
`R^∧ = lim_n R/Iⁿ` of `R` with respect to `I` is Noetherian. -/
@[stacks 0316 "Stated as an instance for `IsNoetherianRing (AdicCompletion I R)`, Mathlib's
spelling of the completion `R^∧ = lim_n R/Iⁿ`."]
public instance _root_.AdicCompletion.isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing I
  obtain ⟨Φ, hΦ⟩ := exists_surjective_ringHom_mvPowerSeries (fun i : (s : Set R) => (i : R))
    (by rw [Subtype.range_coe, hs])
  exact isNoetherianRing_of_surjective _ _ Φ hΦ

end DCAG.AdicCompletion.NoetherianRing

@[expose] public section

end

end
