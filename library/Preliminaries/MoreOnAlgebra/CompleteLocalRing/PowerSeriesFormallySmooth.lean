/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteLocalRing/PowerSeriesFormallySmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
import Preliminaries.Topology.Algebra.AdicTopology.QuotientAdic
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Mathlib
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Preliminaries.CommutativeAlgebra.Flat.RegularSequence
public import Preliminaries.MoreOnAlgebra.TopologicalRings.Completion
import Preliminaries.CommutativeAlgebra.LocalRing.AdicCompleteRingEquiv
public import Mathlib.RingTheory.MvPowerSeries.Ideal
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Preliminaries.CommutativeAlgebra.AdicCompletion.LiftToComplete
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CoefficientRing
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.DimensionTheorem
public import Preliminaries.CommutativeAlgebra.KrullDimension.GoingUpGoingDown
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.RingHom.Smooth
public import Preliminaries.CommutativeAlgebra.CohenRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.HomExt
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
public import Preliminaries.Tags.StacksAttribute
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Nilpotent
import Preliminaries.CommutativeAlgebra.AdicCompletion.LiftToComplete

/-!
# Formal smoothness of power series rings

A power series ring in finitely many variables over a field of characteristic zero, over a field of
characteristic `p` or over a Cohen ring is formally smooth over `ℚ`, `𝔽_p` or `ℤ`, for the topology
of its maximal ideal.

A lift is constructed on the coefficients first.  The variables go to nilpotent elements of the
square-zero extension, so their images can be lifted freely and substituted.

## Main results

* `RingHom.FormallySmoothNAdic.mvPowerSeries_C_comp`: if `R₀ → R` is formally smooth for the
  topology of the maximal ideal of `R`, then so is `R₀ → R⟦X₁, …, Xₙ⟧`.
* `RingHom.FormallySmoothNAdic.algebraMap_int_of_isCohenRing`: a Cohen ring is formally smooth over
  `ℤ` for the topology of its maximal ideal.
* `isFormallySmooth_mvPowerSeries`: the three cases.

## References

* [Stacks Project, Tag 07NL](https://stacks.math.columbia.edu/tag/07NL)
-/

public section

open IsLocalRing DCAG.CompleteLocalRing.RegularSubring

universe u v w

namespace RingHom

/-- An ideal spanned by finitely many nilpotent elements is nilpotent. -/
private lemma isNilpotent_span_range {A ι : Type*} [CommRing A] [_root_.Finite ι] {a : ι → A}
    (ha : ∀ i, IsNilpotent (a i)) : IsNilpotent (Ideal.span (Set.range a)) :=
  (Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (Set.finite_range a))).2 <|
    Ideal.span_le.2 <| by rintro _ ⟨i, rfl⟩; exact ha i

private theorem FormallySmoothNAdic.mvPowerSeries_C_comp_aux {R : Type w} [CommRing R] {n : ℕ}
    {A : Type u} [CommRing A] {J : Ideal A} (hJ : J ^ 2 = ⊥) {ψ : MvPowerSeries (Fin n) R →+* A ⧸ J}
    {a : Fin n → A} (ha : ∀ (i : Fin n), (Ideal.Quotient.mk J) (a i) = ψ (MvPowerSeries.X i))
    (hψX : ∀ (i : Fin n), IsNilpotent (ψ (MvPowerSeries.X i))) {i : Fin n} :
    IsNilpotent (a i) := by
  obtain ⟨m, hm⟩ := hψX i
  refine ⟨m * 2, ?_⟩
  rw [← ha, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
  rw [pow_mul, ← Ideal.mem_bot, ← hJ]
  exact Ideal.pow_mem_pow hm 2

/-- If `R₀ → R` is formally smooth for the topology of the maximal ideal of `R`, then so is the
composite with `R → R⟦X₁, …, Xₙ⟧` for the topology of the maximal ideal of the power series ring. -/
theorem FormallySmoothNAdic.mvPowerSeries_C_comp {R₀ : Type v} {R : Type w} [CommRing R₀]
    [CommRing R] [IsLocalRing R] {φ : R₀ →+* R}
    (hφ : FormallySmoothNAdic.{u, v, w} φ (maximalIdeal R)) (n : ℕ) :
    FormallySmoothNAdic.{u, v, w} ((MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R).comp φ)
      (maximalIdeal (MvPowerSeries (Fin n) R)) := by
  intro A _ J hJ f ψ hcomm ⟨k, hk, hψ⟩
  have hC : (maximalIdeal R).map (MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R) ≤
      maximalIdeal _ := by
    rw [maximalIdeal_mvPowerSeries]
    exact le_sup_left
  have hX (i : Fin n) : (MvPowerSeries.X i : MvPowerSeries (Fin n) R) ∈ maximalIdeal _ := by
    simp [mem_maximalIdeal, MvPowerSeries.isUnit_iff_constantCoeff]
  obtain ⟨c, hcψ, hcφ⟩ := hφ A J hJ f (ψ.comp MvPowerSeries.C) (by rwa [comp_assoc])
    ⟨k, hk, fun x hx ↦ hψ <| Ideal.pow_right_mono hC k <|
      Ideal.map_pow (MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R) _ k ▸
        Ideal.mem_map_of_mem _ hx⟩
  choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (ψ (MvPowerSeries.X i))
  have hψX (i : Fin n) : IsNilpotent (ψ (MvPowerSeries.X i)) :=
    ⟨k, by rw [← map_pow]; exact hψ (Ideal.pow_mem_pow (hX i) k)⟩
  have haX (i : Fin n) : IsNilpotent (a i) :=
    FormallySmoothNAdic.mvPowerSeries_C_comp_aux hJ ha hψX
  have := IsAdicComplete.of_isNilpotent _ (isNilpotent_span_range haX)
  have := IsAdicComplete.of_isNilpotent _ (isNilpotent_span_range hψX)
  obtain ⟨g, hgX, hgC⟩ := exists_eval₂Hom
    (Ideal.span (Set.range a)) a (fun i ↦ Ideal.subset_span ⟨i, rfl⟩) c
  refine ⟨g, mvPowerSeries_hom_ext
    (Ideal.span (Set.range fun i ↦ ψ (MvPowerSeries.X i))) n _ _
    (fun r ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_, ?_⟩
  · simpa [hgC] using congr($hcψ r)
  · simp [hgX, ha]
  · exact Ideal.subset_span ⟨i, by simp [hgX, ha]⟩
  · ext r
    simpa [hgC] using congr($hcφ r)

/-- A Cohen ring is formally smooth over `ℤ` for the topology of its maximal ideal. -/
theorem FormallySmoothNAdic.algebraMap_int_of_isCohenRing (Λ : Type w) [CommRing Λ] [IsDomain Λ]
    [IsCohenRing Λ] :
    FormallySmoothNAdic.{u} (algebraMap ℤ Λ) (maximalIdeal Λ) := by
  intro A _ J hJ f ψ hcomm ⟨k, _, hψ⟩
  obtain ⟨p, hp, hm⟩ := IsCohenRing.exists_prime_maximalIdeal_eq_span (R := Λ)
  have hpm : (p : Λ) ∈ maximalIdeal Λ := hm ▸ Ideal.mem_span_singleton_self _
  have : CharP (ResidueField Λ) p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rwa [← map_natCast (residue Λ), residue_eq_zero_iff]
  have hpA : ((p ^ (k * 2) : ℕ) : A) = 0 := by
    have h : (p : A) ^ k ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa using hψ (Ideal.pow_mem_pow hpm k)
    rw [Nat.cast_pow, pow_mul, ← Ideal.mem_bot, ← hJ]
    exact Ideal.pow_mem_pow h 2
  let I : Ideal Λ := Ideal.span {(p : Λ) ^ (k * 2)}
  have hpΛ : ((p ^ (k * 2) : ℕ) : Λ ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
    exact Ideal.mem_span_singleton_self _
  let : Algebra (ZMod (p ^ (k * 2))) A := (ZMod.castHom (ringChar.dvd hpA) A).toAlgebra
  let : Algebra (ZMod (p ^ (k * 2))) (Λ ⧸ I) :=
    (ZMod.castHom (ringChar.dvd hpΛ) (Λ ⧸ I)).toAlgebra
  have hI : ∀ x ∈ I, ψ x = 0 := fun x hx ↦ hψ <| (Ideal.span_singleton_le_iff_mem _).2
    (Ideal.pow_le_pow_right (by lia) (Ideal.pow_mem_pow hpm (k * 2))) hx
  have := IsCohenRing.formallySmooth_quotient_span_pow p (k * 2) Λ
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift J ⟨2, hJ⟩
    ({ Ideal.Quotient.lift I ψ hI with
        commutes' := fun z ↦ congr($(RingHom.ext_zmod
          ((Ideal.Quotient.lift I ψ hI).comp (algebraMap _ _)) (algebraMap _ _)) z) } :
      Λ ⧸ I →ₐ[ZMod (p ^ (k * 2))] A ⧸ J)
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk I), RingHom.ext fun x ↦
    congr($hg (Ideal.Quotient.mk I x)), Subsingleton.elim _ _⟩

/-- An algebra that is formally smooth is so for every adic topology. -/
theorem FormallySmoothNAdic.algebraMap (R : Type v) (S : Type w) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FormallySmooth R S] (n : Ideal S) :
    FormallySmoothNAdic.{u} (algebraMap R S) n := by
  intro A _ J hJ f ψ hcomm _
  let : Algebra R A := f.toAlgebra
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift J ⟨2, hJ⟩
    ({ ψ with commutes' := fun r ↦ congr($hcomm r) } : S →ₐ[R] A ⧸ J)
  exact ⟨g.toRingHom, congrArg AlgHom.toRingHom hg, g.comp_algebraMap⟩

end RingHom

/-- If `R` is formally smooth over `R₀` for the topology of its maximal ideal, then so is
`R⟦X₁, …, Xₙ⟧`, with the discrete topology on `R₀`. -/
private theorem isFormallySmooth_algebraMap_mvPowerSeries {R₀ : Type v} {R : Type w} [CommRing R₀]
    [CommRing R] [IsLocalRing R] [Algebra R₀ R] (n : ℕ)
    (h : RingHom.FormallySmoothNAdic.{u} (algebraMap R₀ R) (maximalIdeal R)) :
    @IsFormallySmooth.{u} R₀ (MvPowerSeries (Fin n) R) inferInstance
      (⊥ : Ideal R₀).adicTopology (⊥ : Ideal R₀).ringFilterBasis.isTopologicalRing
      (Ideal.isLinearTopology ⊥) inferInstance
      (maximalIdeal (MvPowerSeries (Fin n) R)).adicTopology
      (maximalIdeal (MvPowerSeries (Fin n) R)).ringFilterBasis.isTopologicalRing
      (Ideal.isLinearTopology _) (algebraMap R₀ (MvPowerSeries (Fin n) R)) := by
  let : TopologicalSpace R₀ := (⊥ : Ideal R₀).adicTopology
  let : IsTopologicalRing R₀ := (⊥ : Ideal R₀).ringFilterBasis.isTopologicalRing
  let : IsLinearTopology R₀ R₀ := Ideal.isLinearTopology ⊥
  have : DiscreteTopology R₀ := is_bot_adic_iff.1 rfl
  let M := maximalIdeal (MvPowerSeries (Fin n) R)
  let : TopologicalSpace (MvPowerSeries (Fin n) R) := M.adicTopology
  let : IsTopologicalRing (MvPowerSeries (Fin n) R) := M.ringFilterBasis.isTopologicalRing
  let : IsLinearTopology (MvPowerSeries (Fin n) R) (MvPowerSeries (Fin n) R) :=
    Ideal.isLinearTopology M
  have hC : (MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R).comp (algebraMap R₀ R) =
      algebraMap R₀ _ := by
    ext x
    simp [MvPowerSeries.algebraMap_apply]
  exact (isFormallySmooth_iff_formallySmoothNAdic _ M rfl).2 (hC ▸ h.mvPowerSeries_C_comp n)

/-- **Stacks 07NL.**  Power series rings over a field of characteristic zero, over a field of
characteristic `p` and over a Cohen ring are formally smooth over `ℚ`, `𝔽_p` and `ℤ`, for the
topologies of their maximal ideals. -/
@[stacks 07NL]
theorem isFormallySmooth_mvPowerSeries (n p : ℕ)
    (K L Λ : Type*) [Field K] [CharZero K] [Field L] [Fact p.Prime] [CharP L p]
    [CommRing Λ] [IsDomain Λ] [IsCohenRing Λ] :
    letI : Algebra (ZMod p) L := ZMod.algebra L p
    @IsFormallySmooth.{u} ℚ (MvPowerSeries (Fin n) K) inferInstance
        (⊥ : Ideal ℚ).adicTopology (⊥ : Ideal ℚ).ringFilterBasis.isTopologicalRing
        (Ideal.isLinearTopology ⊥) inferInstance
        (maximalIdeal (MvPowerSeries (Fin n) K)).adicTopology
        (maximalIdeal (MvPowerSeries (Fin n) K)).ringFilterBasis.isTopologicalRing
        (Ideal.isLinearTopology _) (algebraMap ℚ (MvPowerSeries (Fin n) K)) ∧
      @IsFormallySmooth.{u} (ZMod p) (MvPowerSeries (Fin n) L) inferInstance
          (⊥ : Ideal (ZMod p)).adicTopology
          (⊥ : Ideal (ZMod p)).ringFilterBasis.isTopologicalRing
          (Ideal.isLinearTopology ⊥) inferInstance
          (maximalIdeal (MvPowerSeries (Fin n) L)).adicTopology
          (maximalIdeal (MvPowerSeries (Fin n) L)).ringFilterBasis.isTopologicalRing
          (Ideal.isLinearTopology _) (algebraMap (ZMod p) (MvPowerSeries (Fin n) L)) ∧
        @IsFormallySmooth.{u} ℤ (MvPowerSeries (Fin n) Λ) inferInstance
          (⊥ : Ideal ℤ).adicTopology (⊥ : Ideal ℤ).ringFilterBasis.isTopologicalRing
          (Ideal.isLinearTopology ⊥) inferInstance
          (maximalIdeal (MvPowerSeries (Fin n) Λ)).adicTopology
          (maximalIdeal (MvPowerSeries (Fin n) Λ)).ringFilterBasis.isTopologicalRing
          (Ideal.isLinearTopology _) (algebraMap ℤ (MvPowerSeries (Fin n) Λ)) := by
  let : Algebra (ZMod p) L := ZMod.algebra L p
  have := Algebra.formallySmooth_of_perfectField ℚ K
  have := Algebra.formallySmooth_of_perfectField (ZMod p) L
  exact ⟨isFormallySmooth_algebraMap_mvPowerSeries n (.algebraMap ℚ K _),
    isFormallySmooth_algebraMap_mvPowerSeries n (.algebraMap (ZMod p) L _),
    isFormallySmooth_algebraMap_mvPowerSeries n (.algebraMap_int_of_isCohenRing Λ)⟩
