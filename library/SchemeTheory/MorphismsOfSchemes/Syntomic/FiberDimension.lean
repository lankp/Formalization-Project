/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/FiberDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Local
public import Mathlib.AlgebraicGeometry.Fiber
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.LocalCriterion
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.GlobalFromLocal
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
public import Preliminaries.Topology.Dimension.Krull

/-!
# Dimension of the fibres of a relative global complete intersection

* `AlgebraicGeometry.fiberDimensionAt_eq_card_sub_card`: the fibres of a relative global complete
  intersection with `n` variables and `c` equations have dimension `n - c` at every point.

## References

* [Stacks Project, Tag 02K0](https://stacks.math.columbia.edu/tag/02K0)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The spectrum of a global complete intersection `A` over a field has dimension `dim A` at every
point. -/
private lemma localDimension_eq_of_globalCompleteIntersection
    {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (h : IsGlobalCompleteIntersection k A) (x : PrimeSpectrum A) :
    topologicalKrullDimAt (PrimeSpectrum A) x = ringKrullDim A := by
  classical
  rcases h with hzero | ⟨n, c, rel, e, hcn, hdim⟩
  · have : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨x⟩
    exact False.elim (not_subsingleton_iff_nontrivial.mpr this hzero)
  have : Algebra.FiniteType k A :=
    IsGlobalCompleteIntersection.finiteType k
      (Or.inr ⟨n, c, rel, e, hcn, hdim⟩ : IsGlobalCompleteIntersection k A)
  obtain ⟨g, hg, hle⟩ :=
    PrimeSpectrum.exists_notMem_topologicalKrullDim_basicOpen_le_topologicalKrullDimAt x
  have hne : ¬ Subsingleton (Localization.Away g) := by
    intro hs
    have hx : x ∈ Set.range (PrimeSpectrum.comap
        (algebraMap A (Localization.Away g))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
      exact hg
    obtain ⟨y, hy⟩ := hx
    have : Nontrivial (Localization.Away g) :=
      PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨y⟩
    exact (not_subsingleton_iff_nontrivial.mpr this) hs
  have hdimloc := ringKrullDim_localizationAway_quotient_span_range k A g n c rel e hdim hne
  have hlow : ringKrullDim A ≤
      topologicalKrullDimAt (PrimeSpectrum A) x := by
    rw [hdim, ← hdimloc]
    exact (PrimeSpectrum.ringKrullDim_le_topologicalKrullDim_basicOpen g _).trans hle
  have hupp : topologicalKrullDimAt (PrimeSpectrum A) x ≤ ringKrullDim A := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
    exact le_iSup _ x
  exact le_antisymm hupp hlow

/-- The fibres of a relative global complete intersection are global complete intersections over the
residue fields. -/
private lemma globalCompleteIntersection_fiber
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {ι σ : Type*} [Finite ι] [Finite σ] (P : Algebra.Presentation R S ι σ)
    [P.IsRelativeGlobalCompleteIntersection] (p : Ideal R) [p.IsPrime] :
    IsGlobalCompleteIntersection p.ResidueField (p.Fiber S) := by
  classical
  rcases subsingleton_or_nontrivial (p.Fiber S) with h | h
  · exact Or.inl h
  have hdim :=
    ‹P.IsRelativeGlobalCompleteIntersection›.ringKrullDim_fiber_add_card_eq_card p h
  obtain ⟨hcn, hd⟩ := WithBot.le_and_eq_tsub_of_add_natCast_eq hdim
  let Q := (P.baseChange p.ResidueField).reindex
    (Finite.equivFin ι).symm (Finite.equivFin σ).symm
  exact Or.inr ⟨Nat.card ι, Nat.card σ, Q.relation,
    ((Ideal.quotientEquivAlgOfEq p.ResidueField Q.span_range_relation_eq_ker).trans
      (Q.quotientEquiv.restrictScalars p.ResidueField)).symm, hcn, hd⟩

/-- **Stacks 02K0.** Let `S = R[x₁, …, xₙ]/(f₁, …, f_c)` be a relative global complete intersection.
The fibres of `Spec S ⟶ Spec R` have dimension `n - c` at every point. -/
@[stacks 02K0]
lemma fiberDimensionAt_eq_card_sub_card
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {ι σ : Type*} [Finite ι] [Finite σ] (P : Algebra.Presentation R S ι σ)
    [P.IsRelativeGlobalCompleteIntersection] (x : Spec (.of S)) :
    let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) := by
  classical
  dsimp only
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let p : PrimeSpectrum R := f x
  let e := (Spec.fiberToSpecResidueFieldIso R S p).hom.left.homeomorph
  let y : PrimeSpectrum (p.asIdeal.Fiber S) := e (f.asFiber x)
  have hdim := localDimension_eq_of_globalCompleteIntersection
    (globalCompleteIntersection_fiber P p.asIdeal) y
  have hring :=
    ‹P.IsRelativeGlobalCompleteIntersection›.ringKrullDim_fiber_add_card_eq_card
      p.asIdeal (PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨y⟩)
  obtain ⟨_, hd⟩ := WithBot.le_and_eq_tsub_of_add_natCast_eq hring
  calc
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
        topologicalKrullDimAt (PrimeSpectrum (p.asIdeal.Fiber S)) y :=
      topologicalKrullDimAt_eq_of_homeomorph e _
    _ = ringKrullDim (p.asIdeal.Fiber S) := hdim
    _ = _ := hd

end AlgebraicGeometry
