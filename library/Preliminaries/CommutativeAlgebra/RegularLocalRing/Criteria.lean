/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularLocalRing/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.Tags.StacksAttribute

/-!
# Regularity of a local ring from a regular sequence

Let `(R, 𝔪)` be a Noetherian local ring.

## Main results

* `isRegularLocalRing_of_quotient_span_singleton`: if `R/xR` is a regular local ring
  for a nonzerodivisor `x`, then `R` is a regular local ring.
* `isRegularLocalRing_of_isRegular`: the same for a regular sequence `x_1, …, x_r`.
* `PowerSeries.isRegularLocalRing`, `MvPowerSeries.isRegularLocalRing`: a power series ring in
  finitely many variables over a regular local ring is a regular local ring.
* `IsLocalRing.spanFinrank_maximalIdeal_le_add`: for a surjective homomorphism `R → S` of
  Noetherian local rings, `𝔪_R` needs at most as many generators as the kernel and `𝔪_S` together.

## References

* [Stacks Project, Tag 00NU](https://stacks.math.columbia.edu/tag/00NU)
-/

@[expose] public section

/-- For a surjective homomorphism `f : R →+* S` of Noetherian local rings, `𝔪_R` needs at most as
many generators as `ker f` and `𝔪_S` together. -/
theorem IsLocalRing.spanFinrank_maximalIdeal_le_add (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherian R R]
    (f : R →+* S) (hf : Function.Surjective f) :
    Submodule.spanFinrank (IsLocalRing.maximalIdeal R)
      ≤ Submodule.spanFinrank (RingHom.ker f)
          + Submodule.spanFinrank (IsLocalRing.maximalIdeal S) := by
  classical
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S f hf
  have : IsLocalHom f := .of_surjective f hf
  obtain ⟨u, hu, hu'⟩ :=
    (IsNoetherian.noetherian (RingHom.ker f)).exists_span_finset_card_eq_spanFinrank
  obtain ⟨s, hs, hs'⟩ := (IsNoetherian.noetherian
    (IsLocalRing.maximalIdeal S)).exists_span_finset_card_eq_spanFinrank
  let t := s.image (Function.surjInv hf)
  have ht : f '' t = s := by simp [t, Set.image_image, Function.surjInv_eq hf]
  have hm : IsLocalRing.maximalIdeal R = Submodule.span R ((t ∪ u : Finset R) : Set R) := by
    rw [← IsLocalRing.maximalIdeal_comap f, ← hs', ← ht, Ideal.submodule_span_eq, ← Ideal.map_span,
      Ideal.comap_map_of_surjective' f hf, ← hu', Finset.coe_union, Submodule.span_union]
  calc (IsLocalRing.maximalIdeal R).spanFinrank ≤ (t ∪ u).card := by
        rw [hm]
        simpa only [Set.ncard_coe_finset] using
          Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Finset.finite_toSet (t ∪ u))
    _ ≤ u.card + s.card := (Finset.card_union_le _ _).trans
      (add_comm t.card _ ▸ Nat.add_le_add_left Finset.card_image_le _)
    _ = _ := by rw [hu, hs]

/-- **Stacks 00NU**, regular sequence case. Let `R` be a Noetherian local ring, and
`rs` a regular sequence such that `R / (rs)` is a regular local ring. Then `R` is a
regular local ring. -/
@[stacks 00NU "regular sequence",
  ega "IV 19.1.2" "sufficiency direction",
  ega "0 17.1.1" "more general",
  ega "0 17.1.7" "b⇒regularity of A",
  ega "IV 16.9.12" "sufficiency",
  ega "IV 7.9.7" "partial", sga "6 X 7.7" "special case"]
theorem isRegularLocalRing_of_isRegular (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherian R R]
    (rs : List R) (hrs : RingTheory.Sequence.IsRegular R rs)
    (hreg : IsRegularLocalRing (R ⧸ Ideal.ofList rs)) :
    IsRegularLocalRing R := by
  classical
  have hlen : (Ideal.ofList rs).spanFinrank ≤ rs.length := by
    rw [show Ideal.ofList rs = Submodule.span R (rs.toFinset : Set R) by simp [Ideal.ofList]]
    refine le_trans ?_ (List.toFinset_card_le rs)
    simpa only [Set.ncard_coe_finset] using
      Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Finset.finite_toSet rs.toFinset)
  have hgen := IsLocalRing.spanFinrank_maximalIdeal_le_add R (R ⧸ Ideal.ofList rs)
    (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker, add_comm] at hgen
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  calc ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞)
      ≤ (IsLocalRing.maximalIdeal (R ⧸ Ideal.ofList rs)).spanFinrank + rs.length := by
        exact_mod_cast hgen.trans (Nat.add_le_add_left hlen _)
    _ = ringKrullDim (R ⧸ Ideal.ofList rs) + ↑rs.length := by
        rw [hreg.spanFinrank_maximalIdeal]
    _ = ringKrullDim R := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hrs

/-- **Stacks 00NU**, for one element. Let `R` be a Noetherian local ring and `x` a nonzerodivisor
such that `R / xR` is a regular local ring. Then `R` is a regular local ring. -/
@[stacks 00NU "single element",
  ega "IV 19.1.2" "principal J, sufficiency",
  ega "0 17.1.1" "(d) ⇒ (c)",
  ega "0 17.1.7" "r=1: b⇒regularity of A",
  ega "0 17.1.8" "a ⇒ b",
  ega "IV 16.9.12" "special case",
  ega "IV 7.9.7" "partial", sga "6 X 7.7" "special case"]
theorem isRegularLocalRing_of_quotient_span_singleton (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherian R R]
    (x : R) (hx : x ∈ nonZeroDivisors R)
    (hreg : IsRegularLocalRing (R ⧸ Ideal.span {x})) :
    IsRegularLocalRing R := by
  open Pointwise in
  have hsmul : x • (⊤ : Submodule R R) = Ideal.span {x} := by
    ext y
    simp [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton', mul_comm]
  have : Nontrivial (QuotSMulTop x R) :=
    (Submodule.quotEquivOfEq _ _ hsmul).symm.injective.nontrivial (α := R ⧸ Ideal.span {x})
  exact isRegularLocalRing_of_isRegular R [x]
    (.cons (Module.Flat.isSMulRegular_of_nonZeroDivisors hx) (.nil R (QuotSMulTop x R)))
    (by rwa [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq])

/-! ### Power series over a regular local ring -/

/-- A power series ring in one variable over a regular local ring is regular local. -/
theorem PowerSeries.isRegularLocalRing (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsRegularLocalRing (PowerSeries R) := by
  have hX : (PowerSeries.X : PowerSeries R) ∈ IsLocalRing.maximalIdeal (PowerSeries R) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  calc
    ((IsLocalRing.maximalIdeal (PowerSeries R)).spanFinrank : WithBot ℕ∞) ≤
        ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) + 1 := by
      exact_mod_cast (PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_X_mem
        hX).trans_eq
        (by rw [IsLocalRing.map_maximalIdeal_of_surjective _ PowerSeries.constantCoeff_surj])
    _ = ringKrullDim R + 1 := by rw [IsRegularLocalRing.spanFinrank_maximalIdeal]
    _ ≤ ringKrullDim (PowerSeries R) := ringKrullDim_succ_le_ringKrullDim_powerseries

/-- A power series ring in finitely many variables over a regular local ring is regular local. -/
@[ega "0 17.1.4" "more general", sga "1 II 5.6" "forward implication"]
theorem MvPowerSeries.isRegularLocalRing (R : Type*) [CommRing R] [IsRegularLocalRing R] (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero =>
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv
  | succ n ih =>
    have : IsRegularLocalRing (PowerSeries (MvPowerSeries (Fin n) R)) :=
      PowerSeries.isRegularLocalRing _
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv R n).symm.toRingEquiv
