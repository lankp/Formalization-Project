/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeOverField
import Preliminaries.CommutativeAlgebra.Serre.Criterion

/-!
# Normality of complete intersections

A local complete intersection over a field is Cohen–Macaulay.  By Serre's criterion it is therefore
normal if it is regular in codimension one.  In dimension at least two this holds if it is regular
outside a single closed point.

## Main results

* `IsLocalCompleteIntersection.isNormalRing`
* `IsLocalCompleteIntersection.isNormalRing_of_forall_ne`

## References

* [Stacks Project, Tag 00SB](https://stacks.math.columbia.edu/tag/00SB)
* [Stacks Project, Tag 031S](https://stacks.math.columbia.edu/tag/031S)

## Tags

complete intersection, normal ring, Serre's criterion
-/

public section

namespace IsLocalCompleteIntersection

variable {k S : Type*} [Field k] [CommRing S] [Algebra k S]

/-- A local complete intersection over a field which is regular in codimension one is normal.  It is
Cohen–Macaulay by Stacks, Tag 00SB (AxiomMath's
`IsLocalCompleteIntersection.isMaximalCohenMacaulay_localization`), so that Serre's criterion,
Stacks, Tag 031S, applies. -/
theorem isNormalRing (h : IsLocalCompleteIntersection k S)
    (hreg : ∀ (p : Ideal S) [p.IsPrime], p.height ≤ 1 →
      IsRegularLocalRing (Localization.AtPrime p)) : IsNormalRing S := by
  have : Algebra.FiniteType k S := by
    obtain ⟨s, hs, hg⟩ := h
    exact .of_span_eq_top_target s hs fun g hgs ↦ (hg g hgs).finiteType
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth.2
    ⟨hreg, fun p _ ↦ (min_le_right _ _).trans (h.isMaximalCohenMacaulay_localization p).ge⟩

/-- A local complete intersection over a field which is a domain of dimension at least two and is
regular outside a closed point is normal. -/
theorem isNormalRing_of_forall_ne [IsDomain S] (h : IsLocalCompleteIntersection k S)
    (hd : 2 ≤ ringKrullDim S) (m : Ideal S) [m.IsMaximal]
    (hreg : ∀ (p : Ideal S) [p.IsPrime], p ≠ m → IsRegularLocalRing (Localization.AtPrime p)) :
    IsNormalRing S := by
  have : Algebra.FiniteType k S := by
    obtain ⟨s, hs, hg⟩ := h
    exact .of_span_eq_top_target s hs fun g hgs ↦ (hg g hgs).finiteType
  refine h.isNormalRing fun p _ hp ↦ hreg p ?_
  rintro rfl
  rw [(Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim k S).1 p]
    at hd
  exact absurd (hd.trans (WithBot.coe_le_coe.2 hp)) (by decide)

end IsLocalCompleteIntersection
