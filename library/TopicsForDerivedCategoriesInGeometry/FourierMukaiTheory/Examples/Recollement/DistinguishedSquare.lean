/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SubspaceImage
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Recollement.OpenImmersion
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.OpenSubspace

/-!
# The elementary distinguished square of two open subspaces

Let `V` and `W` be open subsets of `|X|` with `V ∪ W = |X|`, for an algebraic space `X`.  The open
subspaces of `V` and `W` form an elementary distinguished square.  For `X = Spec ℤ`, and the open
subsets where `2`, respectively `3`, is invertible, neither open subspace is `X`, and they meet.

## Main results

* `DCAG.Examples.isElementaryDistinguishedSquare_of_union_eq_univ`: the square.
* `DCAG.Examples.exists_isOpen_union_eq_univ_specInt`: the example in `Spec ℤ`.

### Hypotheses shown to hold together

* An elementary distinguished square of quasi-compact and quasi-separated spaces in which neither
  morphism to `X` is an isomorphism. Along such a square weak approximability of the categories
  `D_{qc,S}` and the property P.E.C. pass to `X` (`satisfiesWA_of_isElementaryDistinguishedSquare`,
  [LP26, Proposition 5.8], and `pec_of_isElementaryDistinguishedSquare`, [GL26, Lemma A.8]), and the
  objects with support outside the open subspace are the same on `X` and on the second space
  (`isIso_edsAdj_unit_counit_and_tExact`, [GL26, Lemma A.6]).

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*, Proposition 5.8.
* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

namespace DCAG.Examples

universe u

attribute [local instance] pointTopology

/-- Let `V` and `W` be open subsets of `|X|` with `V ∪ W = |X|`.  The open subspace of `V` and the
inclusion of the open subspace of `W` form an elementary distinguished square. -/
theorem isElementaryDistinguishedSquare_of_union_eq_univ {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X : AlgebraicSpaces B S hS} {V W : Set (Pts X)} (hV : IsOpen V)
    (hW : IsOpen W) (h : V ∪ W = Set.univ) :
    IsElementaryDistinguishedSquare B S hS X.2 (openSubspaceOfPoints B S hS X.1 V)
      (openPointsSubspaceHom B S hS _ W hW).hom where
  isAlgebraicSpace := (openPointsSubspace B S hS _ W hW).2
  isOpenSubspace := isOpenSubspace_openSubspaceOfPoints B S hS X.2 V hV
  isEtale := isEtale_of_isOpenImmersion B S hS (Openness.isOpenImmersion_openPointsSubspaceHom W hW)
  isClosedComplement := by
    rw [range_pointsMap_ι_openSubspaceOfPoints]
    exact hV.isClosed_compl
  isIsoOverComplement := by
    let hc : IsClosed (Set.range (pointsMap B S hS _ (openSubspaceOfPoints B S hS X.1 V).ι))ᶜ :=
      (range_pointsMap_ι_openSubspaceOfPoints B S hS V).symm ▸ hV.isClosed_compl
    let Z := reducedClosedSubspace B S hS X.1 X.2 _ hc
    let t : (⟨Z.toFunctor, (isClosedSubspace_reducedClosedSubspace B S hS X.1 X.2 _ hc).1⟩ :
      AlgebraicSpaces B S hS) ⟶ X := ObjectProperty.homMk Z.ι
    have hr : Set.range (ptsMap t) ⊆ W := by
      refine (range_pointsMap_ι_reducedClosedSubspace B S hS X.1 X.2 _ hc).subset.trans ?_
      rw [range_pointsMap_ι_openSubspaceOfPoints]
      exact Set.compl_subset_iff_union.2 h
    have hle := Openness.range_le_openSubspaceOfPoints W t hr
    have : Mono (openPointsSubspaceHom B S hS _ W hW).hom :=
      inferInstanceAs (Mono (openSubspaceOfPoints B S hS X.1 W).ι)
    refine Subfunctor.isIso_fromPreimage_of_le_range Z _ fun U x hx ↦ ?_
    exact ⟨⟨x, hle U ⟨⟨x, hx⟩, rfl⟩⟩, rfl⟩

/-- In `Spec ℤ` the points at which `2`, respectively `3`, is invertible form open subsets `V` and
`W` with `V ∪ W` everything, `V ∩ W` not empty, and neither `V` nor `W` everything. -/
theorem exists_isOpen_union_eq_univ_specInt (B : BigFppfSite.{0})
    (hS : B.Contains (Spec (.of ℤ))) :
    ∃ V W : Set (Pts (AlgebraicGeometry.yonedaSpace B _ hS (baseObject B _ hS))),
      IsOpen V ∧ IsOpen W ∧ V ∪ W = Set.univ ∧ (V ∩ W).Nonempty ∧ V ≠ Set.univ ∧
        W ≠ Set.univ := by
  let e : Pts (AlgebraicGeometry.yonedaSpace B _ hS (baseObject B _ hS)) ≃ₜ PrimeSpectrum ℤ :=
    schemePointsHomeomorph B _ hS (baseObject B _ hS)
  have key (p : ℤ) (hp : Prime p) :
      e ⁻¹' (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum ℤ)) ≠ Set.univ := fun h ↦ by
    have : e.symm ⟨_, (Ideal.span_singleton_prime hp.ne_zero).2 hp⟩ ∈
      e ⁻¹' (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum ℤ)) := h ▸ Set.mem_univ _
    simp at this
  refine ⟨e ⁻¹' PrimeSpectrum.basicOpen (2 : ℤ), e ⁻¹' PrimeSpectrum.basicOpen (3 : ℤ),
    (PrimeSpectrum.basicOpen (2 : ℤ)).isOpen.preimage e.continuous,
    (PrimeSpectrum.basicOpen (3 : ℤ)).isOpen.preimage e.continuous,
    Set.eq_univ_of_forall fun x ↦ ?_, ⟨e.symm ⟨⊥, Ideal.isPrime_bot⟩, by simp⟩,
    key 2 Int.prime_two, key 3 Int.prime_three⟩
  by_contra hx
  simp only [Set.mem_union, not_or, Set.mem_preimage, SetLike.mem_coe,
    PrimeSpectrum.mem_basicOpen, not_not] at hx
  refine (e x).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  simpa using (e x).asIdeal.sub_mem hx.2 hx.1

end DCAG.Examples
