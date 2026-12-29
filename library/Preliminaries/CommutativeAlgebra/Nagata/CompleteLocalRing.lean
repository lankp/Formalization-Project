/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/CompleteLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.PowerSeries.Ideal

public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Preliminaries.CommutativeAlgebra.Nagata.PowerSeries
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Complete local rings are Nagata

## Main results

* `IsNagataRing.of_isPrecomplete_maximalIdeal`: a Noetherian complete local ring is a Nagata ring.

## References

* [Stacks Project, Tag 0325](https://stacks.math.columbia.edu/tag/0325)
* [Stacks Project, Tag 032D](https://stacks.math.columbia.edu/tag/032D)
* [Stacks Project, Tag 032I](https://stacks.math.columbia.edu/tag/032I)
* [Stacks Project, Tag 032P](https://stacks.math.columbia.edu/tag/032P)
* [Stacks Project, Tag 032Q](https://stacks.math.columbia.edu/tag/032Q)
* [Stacks Project, Tag 032W](https://stacks.math.columbia.edu/tag/032W)
-/

@[expose] public section

universe u

@[expose] public section

namespace DCAG.Nagata.CompleteLocalRing

open IsLocalRing

/-- The multivariable power series ring over a domain is a domain. Mathlib has both halves,
`MvPowerSeries.instNoZeroDivisors` and nontriviality, but not the bundled `IsDomain`; it is a local
instance here because `IsJapaneseRing (MvPowerSeries σ A)` cannot be stated without it. -/
private theorem isDomain_mvPowerSeries {σ : Type*} {A : Type*} [CommRing A] [IsDomain A] :
    IsDomain (MvPowerSeries σ A) := by constructor

attribute [local instance] isDomain_mvPowerSeries

open _root_.AdicCompletion in
/-- Precompleteness passes to surjective images: if `M` is `I`-adically precomplete and
`f : M → N` is a surjective linear map, then `N` is `I`-adically precomplete.

Precompleteness of `M` is surjectivity of `M → AdicCompletion I M`, and adic completion preserves
surjections, so `N → AdicCompletion I N` is surjective already on the image of `f`. -/
private theorem isPrecomplete_of_surjective {R : Type*} [CommRing R] {I : Ideal R}
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsPrecomplete I M] {f : M →ₗ[R] N} (hf : Function.Surjective f) : IsPrecomplete I N := by
  rw [← of_surjective_iff]
  intro y
  obtain ⟨x, rfl⟩ := map_surjective I hf y
  obtain ⟨m, rfl⟩ := of_surjective (I := I) (M := M) x
  exact ⟨f m, (map_of I f m).symm⟩

/-- A local ring which is a quotient of a local ring complete for its maximal-ideal-adic topology
is again complete for its own maximal-ideal-adic topology, the maximal ideal of the image being the
image of the maximal ideal. This is the quotient case of Stacks 0325, without the Noetherian
hypothesis. -/
private theorem isPrecomplete_maximalIdeal_of_surjective {R S : Type u} [CommRing R]
    [IsLocalRing R] [IsPrecomplete (maximalIdeal R) R] [CommRing S] [IsLocalRing S] [Algebra R S]
    (h : Function.Surjective (algebraMap R S)) : IsPrecomplete (maximalIdeal S) S := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective (algebraMap R S) h,
    IsPrecomplete.map_algebraMap_iff]
  exact isPrecomplete_of_surjective (f := Algebra.linearMap R S) h

/-- A field is N-2: the integral closure of a field `K` in a finite extension `L` of its field of
fractions is a submodule of `L`, which is finite-dimensional over `K`. -/
private theorem isJapaneseRing_of_isField {K : Type u} [CommRing K] [IsDomain K]
    (hK : IsField K) : IsJapaneseRing K := by
  let := hK.toField
  refine { finite := fun L _ _ _ _ _ => ?_ }
  have : Module.Finite K (FractionRing K) :=
    Module.Finite.equiv (FractionRing.algEquiv K K).symm.toLinearEquiv
  have : Module.Finite K L := Module.Finite.trans (FractionRing K) L
  exact Module.Finite.of_injective (Subalgebra.val (integralClosure K L)).toLinearMap
    Subtype.val_injective

/-- A Cohen ring is N-2. It is a Noetherian integrally closed domain, complete for the `p`-adic
topology defined by the prime `p` generating its maximal ideal, and its quotient by that ideal is
its residue field, so Tate's theorem (Stacks 032P) applies. -/
@[ega "0 23.1.5" "special case"]
private theorem isJapaneseRing_of_isCohenRing {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    (hΛ : IsCohenRing Λ) : IsJapaneseRing Λ := by
  have := hΛ
  obtain ⟨p, -, hspan⟩ := IsCohenRing.exists_prime_maximalIdeal_eq_span (R := Λ)
  have hmax : (Ideal.span {(p : Λ)}).IsMaximal := hspan ▸ maximalIdeal.isMaximal Λ
  have : (Ideal.span {(p : Λ)}).IsPrime := hmax.isPrime
  have : IsPrecomplete (Ideal.span {(p : Λ)}) Λ := hspan ▸ inferInstance
  exact IsJapaneseRing.of_quotient_span_singleton (p : Λ)
    (isJapaneseRing_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax))

/-- The coefficient ring of a Cohen presentation — a field or a Cohen ring — is Noetherian. -/
private theorem isNoetherianRing_of_isField_or_isCohenRing {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    (h : IsField Λ ∨ IsCohenRing Λ) : IsNoetherianRing Λ := by
  obtain hfield | hcohen := h
  · let := hfield.toField; infer_instance
  · have := hcohen; infer_instance

/-- The coefficient ring of a Cohen presentation — a field or a Cohen ring — is N-2. -/
@[ega "0 23.1.5" "special case"]
private theorem isJapaneseRing_of_isField_or_isCohenRing {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    (h : IsField Λ ∨ IsCohenRing Λ) : IsJapaneseRing Λ :=
  h.elim isJapaneseRing_of_isField isJapaneseRing_of_isCohenRing

/-- The power series ring in `d` variables over a Noetherian N-2 domain is N-2, by `d`-fold
application of Stacks 032Q along `MvPowerSeries.finSuccEquiv`. -/
@[ega "0 23.1.4" "more general", ega "0 23.1.5" "special case"]
private theorem isJapaneseRing_mvPowerSeries_fin {Λ : Type u} [CommRing Λ] [IsDomain Λ]
    [IsNoetherianRing Λ] (hΛ : IsJapaneseRing Λ) (d : ℕ) :
    IsJapaneseRing (MvPowerSeries (Fin d) Λ) := by
  induction d with
  | zero =>
      exact IsJapaneseRing.of_ringEquiv
        (MvPowerSeries.isEmptyEquiv (Fin 0) Λ).symm.toRingEquiv hΛ
  | succ n ih =>
      exact IsJapaneseRing.of_ringEquiv
        (MvPowerSeries.finSuccEquiv Λ n).symm.toRingEquiv (PowerSeries.isJapaneseRing ih)

/-- **A Noetherian complete local domain is N-2.** This is the content of Stacks 032W: `R` is an
injective finite extension of a power series ring `Λ[[X_1, …, X_d]]` whose coefficient ring `Λ` is
a field or a Cohen ring (Stacks 032D), that power series ring is N-2, and N-2 ascends along an
injective quasi-finite extension of domains (Stacks 032I). -/
@[ega "0 23.1.5"]
private theorem isJapaneseRing_of_isPrecomplete_maximalIdeal (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [IsDomain R] [IsPrecomplete (maximalIdeal R) R] :
    IsJapaneseRing R := by
  have : IsAdicComplete (maximalIdeal R) R := ⟨⟩
  obtain ⟨d, Λ, hring, hdom, hcase, -, -, f, hinj, hfin, -⟩ :=
    IsLocalRing.exists_injective_finite_mvPowerSeries R
  let := hring
  let := hdom
  let := isNoetherianRing_of_isField_or_isCohenRing hcase
  let : Algebra (MvPowerSeries (Fin d) Λ) R := f.toAlgebra
  have : FaithfulSMul (MvPowerSeries (Fin d) Λ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Module.Finite (MvPowerSeries (Fin d) Λ) R := hfin
  exact isJapaneseRing_of_quasiFinite
    (isJapaneseRing_mvPowerSeries_fin (isJapaneseRing_of_isField_or_isCohenRing hcase) d)

/-- **A Noetherian complete local ring is a Nagata ring.** If `R` is Noetherian, local, and
complete for the topology defined by its maximal ideal `m`, then `R` is a Nagata ring: for every
prime `p ⊆ R` the quotient domain `R ⧸ p` is N-2 (Japanese).

Completeness is asked for as `IsPrecomplete (IsLocalRing.maximalIdeal R) R`; the Hausdorff half
of `IsAdicComplete` is automatic for a Noetherian local ring, so a ring with
`IsAdicComplete (IsLocalRing.maximalIdeal R) R` satisfies the hypothesis by inference. -/
@[stacks 032W, ega "0 23.1.5" "more general"]
public theorem _root_.IsNagataRing.of_isPrecomplete_maximalIdeal {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [IsPrecomplete (IsLocalRing.maximalIdeal R) R] :
    IsNagataRing R := by
  refine ⟨inferInstance, fun p hp => ?_⟩
  have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
  let : IsLocalRing (R ⧸ p) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsPrecomplete (maximalIdeal (R ⧸ p)) (R ⧸ p) :=
    isPrecomplete_maximalIdeal_of_surjective (R := R) Ideal.Quotient.mk_surjective
  exact isJapaneseRing_of_isPrecomplete_maximalIdeal (R ⧸ p)

end DCAG.Nagata.CompleteLocalRing

end

@[expose] public section

end
