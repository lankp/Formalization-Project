/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteLocalRing/MinimalRegularPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Blowup.Defs
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.CommutativeAlgebra.NodalChart.Regularity
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Colimit
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularStalk
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A complete local ring is a quotient of a regular local ring of its embedding dimension

By the Cohen structure theorem a Noetherian complete local ring is a quotient of a regular local
ring.  Here the regular local ring is chosen such that its maximal ideal needs as many generators as
that of the quotient.  No coefficient field is needed, so the result holds in mixed characteristic.

## Main results

* `IsRegularLocalRing.exists_surjective_spanFinrank_maximalIdeal_eq`: a quotient of a regular local
  ring is a quotient of one of its own embedding dimension.
* `IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq`: a Noetherian
  complete local ring is a quotient of a regular local ring of its embedding dimension.

## References

* [Stacks Project, Tag 032A](https://stacks.math.columbia.edu/tag/032A)
* [Stacks Project, Tag 00NR](https://stacks.math.columbia.edu/tag/00NR)
-/

public section

open IsLocalRing

universe u v

/-- A local ring that is a quotient of a regular local ring is a quotient of a regular local ring
whose maximal ideal needs as many generators as its own. -/
theorem IsRegularLocalRing.exists_surjective_spanFinrank_maximalIdeal_eq {S : Type v}
    {R : Type v} [CommRing S] [CommRing R] [IsRegularLocalRing S] [IsLocalRing R]
    (φ : S →+* R) (hφ : Function.Surjective φ) :
    ∃ (S' : Type v) (_ : CommRing S') (_ : IsRegularLocalRing S') (ψ : S' →+* R),
      Function.Surjective ψ ∧
        (maximalIdeal S').spanFinrank = (maximalIdeal R).spanFinrank := by
  induction hN : (maximalIdeal S).spanFinrank using Nat.strong_induction_on generalizing S with
  | _ N ih =>
    by_cases hker : RingHom.ker φ ≤ maximalIdeal S ^ 2
    · refine ⟨S, inferInstance, inferInstance, φ, hφ,
        le_antisymm (DCAG.spanFinrank_maximalIdeal_le_of_ker_le_sq φ hφ hker) ?_⟩
      rw [← IsLocalRing.map_maximalIdeal_of_surjective φ hφ]
      exact Ideal.spanFinrank_map_le_of_fg φ (IsNoetherian.noetherian _)
    · obtain ⟨x, hxker, hx2⟩ := Set.not_subset.mp hker
      have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
      have hx : x ∈ maximalIdeal S := by
        rw [← IsLocalRing.maximalIdeal_comap φ, Ideal.mem_comap, RingHom.mem_ker.mp hxker]
        exact zero_mem _
      have : IsRegularLocalRing (S ⧸ Ideal.span {x}) :=
        DCAG.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton hx hx2
      have hlt := DCAG.RegularLocalRing.SpanFinrank.spanFinrank_maximalIdeal_succ_le_of_surjective
        (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective hx hx2
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x))
      have hspan : Ideal.span {x} ≤ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).mpr hxker
      have H : ∀ a ∈ Ideal.span {x}, φ a = 0 := fun a ha ↦ RingHom.mem_ker.mp (hspan ha)
      exact ih _ (by lia) (Ideal.Quotient.lift (Ideal.span {x}) φ H)
        (Ideal.Quotient.lift_surjective_of_surjective _ H hφ) rfl

/-- A Noetherian complete local ring is a quotient of a regular local ring of the same embedding
dimension. -/
@[sga "2 IV 4.8",
  sga "2 IX 1.5",
  sga "2 IX 2.3",
  sga "2 XIV 5.2" "more general",
  sga "2 XIV 5.3" "partial"]
theorem IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsRegularLocalRing S) (φ : S →+* R),
      Function.Surjective φ ∧
        (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank := by
  obtain ⟨n, Λ, _, _, hΛ, φ, hφ⟩ :=
    (IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries R).2
      (IsNoetherian.noetherian _)
  have : IsRegularLocalRing Λ := by
    rcases hΛ with hΛ | hΛ
    · let := hΛ.toField
      infer_instance
    · have := hΛ.toIsDiscreteValuationRing
      infer_instance
  have := MvPowerSeries.isRegularLocalRing Λ n
  exact IsRegularLocalRing.exists_surjective_spanFinrank_maximalIdeal_eq φ hφ
