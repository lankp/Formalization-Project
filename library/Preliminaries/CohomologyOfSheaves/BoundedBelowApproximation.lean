/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedBelowApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.SheafLevel
public import Preliminaries.DerivedCategories.Embedding.StupidTruncHomology

/-!
# Strictly perfect approximations with no terms below the degree they approximate from

An `m`-pseudo-coherent complex of `𝒪_X`-modules admits, near every point, an approximation by a
strictly perfect complex in degrees at least `m`. This file upgrades that approximation to one
whose source has no terms below degree `m`, over the same open set: one replaces the strictly
perfect complex `P` by its stupid truncation `σ^{≥m}P` and precomposes with the inclusion
`σ^{≥m}P ⟶ P`, which is an isomorphism on cohomology above `m` and surjective in degree `m` and
therefore preserves both halves of the approximation condition.

The upgrade is what makes the strictly perfect source eligible for Stacks 08C8
(`DCAG.PseudoCoherence.DerivedCharacterization.exists_local_lift_homotopy`), whose hypothesis is
  exactly the vanishing of the
source below the degree from which the target map is an isomorphism on cohomology. Stacks
performs it inside the proof of 08CD as "we may replace `K` by `σ_{≥m+1}K`"; the statement below
is at a general degree, so that reading is the case `m := m + 1`.

## Main results

* `StrictlyPerfect.isStrictlyPerfect_stupidTrunc`: the stupid truncation of a strictly perfect
  complex along any embedding of complex shapes is strictly perfect.

## Implementation notes

The truncation does not move the open set, so the second statement is the defining property of
`AlgebraicGeometry.RingedSpace.IsPseudoCoherentComplexFrom` with one conjunct added, not a weaker
statement over a smaller neighbourhood. Both halves of its conclusion come from
`HomologicalComplex.homologyMap_comp`: above `m` an isomorphism composed with an isomorphism, and
in degree `m` an epimorphism composed with an epimorphism.

Strict perfection of the truncation needs no hypothesis — every term of the truncation is either
a term of the complex or zero — and the proof uses nothing about the embedding beyond
`stupidTruncXIso`, so it is stated for an arbitrary embedding rather than only for
`ComplexShape.embeddingUpIntGE`.

## References

* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 08CD](https://stacks.math.columbia.edu/tag/08CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace StrictlyPerfect

universe u

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- Each term of a stupid truncation is either zero or isomorphic to the same term of the
complex. -/
private theorem isZero_or_nonempty_iso_stupidTrunc_X {ι : Type*} {c : ComplexShape ι}
    (E : CochainComplex (OXMod.{u} X) ℤ) (e : c.Embedding (ComplexShape.up ℤ)) [e.IsRelIff]
    (i : ℤ) : IsZero ((E.stupidTrunc e).X i) ∨ Nonempty ((E.stupidTrunc e).X i ≅ E.X i) := by
  by_cases him : ∃ j, e.f j = i
  · obtain ⟨j, hji⟩ := him
    exact Or.inr ⟨E.stupidTruncXIso e hji⟩
  · exact Or.inl (E.isZero_stupidTrunc_X e i (by simpa using him))

/-- **The stupid truncation of a strictly perfect complex is strictly perfect.** Each of its
terms is either a term of the complex, through `HomologicalComplex.stupidTruncXIso`, or zero, so
both the finiteness of the nonzero terms and the direct-summand condition are inherited. -/
theorem isStrictlyPerfect_stupidTrunc {ι : Type*} {c : ComplexShape ι}
    (E : CochainComplex (OXMod.{u} X) ℤ) (hE : IsStrictlyPerfect E)
    (e : c.Embedding (ComplexShape.up ℤ)) [e.IsRelIff] :
    IsStrictlyPerfect (E.stupidTrunc e) where
  bounded := by
    refine hE.bounded.subset fun i hi hEi => hi ?_
    obtain h | h := isZero_or_nonempty_iso_stupidTrunc_X E e i
    · exact h
    · exact hEi.of_iso h.some
  directSummand i := by
    rcases isZero_or_nonempty_iso_stupidTrunc_X E e i with h | h
    · exact DCAG.Cohomology.PerfectCanonicalTruncation.isDirectSummandOfFiniteFree_of_isZero h
    · exact isDirectSummandOfFiniteFree_of_iso h.some (hE.directSummand i)

end StrictlyPerfect

end
