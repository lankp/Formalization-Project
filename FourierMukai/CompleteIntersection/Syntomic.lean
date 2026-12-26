/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.DerivedInvariance
public import FourierMukai.CompleteIntersection.FibrePartners
public import FourierMukai.ForStacks.AlgebraicGeometry.LocalCompleteIntersection
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.FiberCriterion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.QuasiFinite
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Fibre

/-!
# Syntomic morphisms and Fourier–Mukai partners

Let $f_i \colon Y_i \to S$, $i = 1, 2$, be proper flat morphisms to a Noetherian scheme that are
Fourier–Mukai $S$-partners.  Then $f_1$ is syntomic if and only if $f_2$ is.

## Main results

* `FourierMukai.CompleteIntersection.syntomic_iff_isLocalCompleteIntersection_fiber`: a flat
  morphism locally of finite presentation is syntomic if and only if its fibres are local complete
  intersections.
* `FourierMukai.CompleteIntersection.syntomic_iff_of_areFourierMukaiPartners`: [Lan26l,
  Corollary 1.5].

## References

* [GL26], Corollary 12.5 (1)
* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Corollary 1.5
* [Stacks Project, Tags 01UF, 01UG](https://stacks.math.columbia.edu)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace FourierMukai.CompleteIntersection

variable {S Y₁ Y₂ : Scheme.{u}}

/-- The fibres of a proper morphism are proper over the residue fields. -/
instance instIsProperFiberToSpecResidueField {X : Scheme.{u}} (f : X ⟶ S) [IsProper f] (s : S) :
    IsProper (f.fiberToSpecResidueField s) :=
  inferInstanceAs (IsProper (Limits.pullback.snd f (S.fromSpecResidueField s)))

/-- A flat morphism $f \colon X \to S$ locally of finite presentation is syntomic if and only
if every fibre $X_s$ is a local complete intersection (Stacks, Tag 01UF, AxiomMath's
`AlgebraicGeometry.syntomic_of_lci_fibers`, and Stacks, Tag 01UG). -/
theorem syntomic_iff_isLocalCompleteIntersection_fiber {X : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] :
    Syntomic f ↔ ∀ s : S,
      haveI := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField s)
      (f.fiber s).IsLocalCompleteIntersection := by
  refine ⟨fun hf s ↦ ?_, fun h ↦ syntomic_of_lci_fibers f fun s ↦ ?_⟩
  all_goals
    have := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField s)
  · exact (Scheme.isLocalCompleteIntersection_iff_syntomic (S.residueField s)
      (f.fiberToSpecResidueField s)).2 (isLocalCompleteIntersectionOverField_fiber_of_syntomic hf s)
  · exact (Scheme.isLocalCompleteIntersection_iff_syntomic (S.residueField s)
      (f.fiberToSpecResidueField s)).1 (h s)

/-- **Corollary 1.5** (`cor:syntomic`).  Let $S$ be a Noetherian scheme and $f_i \colon Y_i \to S$,
$i = 1, 2$, proper flat morphisms that are Fourier–Mukai $S$-partners.  Then $f_1$ is syntomic if
and only if $f_2$ is.

For every $s \in S$ the fibres $Y_{1,s}$ and $Y_{2,s}$ are Fourier–Mukai partners over $\kappa(s)$
by [GL26, Corollary 12.5 (1)] (`exists_linear_equivalence_fiber_of_areFourierMukaiPartners`), so
$Y_{1,s}$ is a local complete intersection if and only if $Y_{2,s}$ is, by [Lan26l, Theorem 1.2];
and Stacks, Tag 01UF, applies.

Source statement: Let $S$ be a Noetherian scheme. Consider proper flat morphisms $f_i\colon Y_i \to
S$ of schemes which are Fourier--Mukai $S$-partners. Then $f_1$ is syntomic if, and only if, $f_2$
is such. -/
@[paper Lan26l "cor:syntomic"]
theorem syntomic_iff_of_areFourierMukaiPartners [IsNoetherian S] (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
    [IsProper f₁] [Flat f₁] [IsProper f₂] [Flat f₂] (h : AreFourierMukaiPartners f₁ f₂) :
    Syntomic f₁ ↔ Syntomic f₂ := by
  rw [syntomic_iff_isLocalCompleteIntersection_fiber,
    syntomic_iff_isLocalCompleteIntersection_fiber]
  refine forall_congr' fun s ↦ ?_
  obtain ⟨Φ, _, _, _, hΦ⟩ := exists_linear_equivalence_fiber_of_areFourierMukaiPartners f₁ f₂ h s
  exact isLocalCompleteIntersection_iff_of_isEquivalence (S.residueField s)
    (f₁.fiberToSpecResidueField s) (f₂.fiberToSpecResidueField s) Φ hΦ

end FourierMukai.CompleteIntersection
