/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.DeltaQc
public import TopicsForDerivedCategoriesInGeometry.Perfectness.FibreBounds
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.Descent
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.Etale
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.Representatives
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded

/-!
# Descent of perfectness along flat surjective morphisms

Let `f : Y ⟶ X` be a flat surjective morphism of Noetherian algebraic spaces.  If `Lf^*E` is
perfect, so is `E ∈ D_qc(X)`: pseudo-coherence and boundedness descend, and each point of `X` has a
representative that factors through `Y`, at which the derived fibre of `E` is bounded.  By the first
theorem below this gives perfectness ([GL26, Proposition 3.12]).

## Main results

* `perf_of_fibreBoundedSome`: a pseudo-coherent `E ∈ D^b_qc(X)` is perfect if at each point the
  derived fibre at some representative is bounded.
* `perf_of_perf_pull_of_flat_surjective`: perfectness descends along `f`.

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Proposition 3.12.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 073B.

## Tags

perfect complex, pseudo-coherent, flat descent, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Perfectness

open ZeroObject DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 3.12, (5) ⇒ (1)** (`prop:perfectness4_some` ⇒ `prop:perfectness1`): for `X`
quasi-compact and `E ∈ D^b_qc(X)` pseudo-coherent, if every point of `X` has a representative `i`
with `Li^*E ∈ D^b_qc(Spec k)`, then `E` is perfect.  As in GL26: Lemma 3.8 gives (5) ⇒ (4), and (4)
⇒ (1) holds for quasi-compact `X` (`perf_of_fibreBounded`). -/
theorem perf_of_fibreBoundedSome {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) (h : FibreBoundedSome X E) : AlgebraicSpace.Perf X
      E := by
  refine perf_of_fibreBounded hXqc hE hpc fun x ↦ ?_
  obtain ⟨i, hi, hib⟩ := h x.point
  exact ((exists_dbCoh_pull_iff_forall_dbCoh_pull x.point E hpc).1
    ⟨i, hi, hib,
      AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback i.hom E hpc⟩ x rfl).1

/-- **Proposition 3.12, last claim** (`prop:perfectness`): for a flat surjective morphism
`f : Y ⟶ X` of Noetherian algebraic spaces and `E ∈ D_qc(X)`, if `Lf^*E` is perfect, then `E` is
perfect.

`E` is pseudo-coherent and bounded, as `Lf^*E` is, and each point of `X` has a representative
through `Y`, at which the derived fibre of `E` is bounded; so `perf_of_fibreBoundedSome` applies.

Source statement: Lastly, let $f\colon Y \to X$ be a flat surjective morphism of Noetherian
algebraic spaces and $E\in D_{\operatorname{qc}}(X)$. If $\mathbf{L}f^\ast E\in
\operatorname{Perf}(Y)$, then $E\in \operatorname{Perf}(X)$. -/
@[paper GL26 "prop:perfectness" "(last claim)"]
theorem perf_of_perf_pull_of_flat_surjective
    {X Y : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y)
    (f : Y ⟶ X) (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X)
    (hE : AlgebraicSpace.Dqc X E) (h : AlgebraicSpace.Perf Y ((pull f).obj E)) : AlgebraicSpace.Perf
      X E := by
  have hpcY : AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E) :=
    RingedSite.isPseudoCoherent_of_isPerfect_general _ h
  have hpc : AlgebraicSpace.IsPseudoCoherent X E :=
    (isPseudoCoherent_iff_isPseudoCoherent_pull hX
      hY f hf hs E hE).2 hpcY
  have hbY : Dbqc Y ((pull f).obj E) :=
    dbqc_of_iso ((smallEtaleDerivedTensorProduct B S hS Y).unitIso _)
      ((DCAG.Perfectness.hasFiniteFlatDimension_of_perf hY.1 h).2 _
        (dbqc_structureDerived Y))
  have hb : Dbqc X E := RelativelyPerfect.dbqc_of_dbqc_pull
    f hf hs hE hbY
  have hfibY : FibreBounded Y ((pull f).obj E) :=
    (perf_iff_fibreBounded hY.1 hY.2.1 hbY hpcY).1 h
  refine perf_of_fibreBoundedSome hX.1 hb hpc fun p ↦ ?_
  obtain ⟨Q, hQ⟩ := hs p
  obtain ⟨q, rfl⟩ := Quot.exists_rep Q
  let q' : Representative X := q.map B S hS Y.1 f.hom
  have hq' : q'.hom = Representative.hom q ≫ f := FieldValuedPoint.toSpace_map X f q
  exact ⟨q', hQ, dbqc_of_iso (eqToIso (congrArg (fun g ↦ (pull g).obj E) hq') ≪≫
    ((BaseChange.pullComp B S hS (Representative.hom q) f).app E)).symm (hfibY q)⟩

end DCAG.Perfectness
