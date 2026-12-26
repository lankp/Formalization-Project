/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Mates.DeltaQc
import FourierMukai.Perfectness.FibreBounds
import FourierMukai.Perfectness.Locality.Descent
import FourierMukai.Perfectness.Locality.Etale
import FourierMukai.Perfectness.Locality.Representatives
import FourierMukai.RelativelyPerfect.Bounded

/-!
# Locality of perfectness over algebraic spaces: GL26 Lemmas 3.5, 3.7, 3.8

Guisado Villalgordo–Lank (GL26), §3.  **Lemma 3.5** (`lem:perf_pullback_characterize`; its second
claim is `perf_of_perf_pull_of_etale_surjective`), **Lemma 3.7**
(`lem:pseudocoherence_affine_faithfully_flat_cover`, pseudo-coherence; its second claim is
`isPseudoCoherent_of_pull_of_flat_surjective`) and **Lemma 3.8**
(`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`).

**Proposition 3.12**, (5) ⇒ (1) (`perf_of_fibreBoundedSome`, by Lemma 3.8) and
the **last claim** (`perf_of_perf_pull_of_flat_surjective`): for `f` flat and surjective between
Noetherian algebraic spaces, `Lf^*E` perfect implies `E` perfect.  As in GL26, it is proved by
Lemmas 3.7 and 2.15 and Proposition 3.12, (5) ⇒ (1).

## Main results

* `perf_iff_exists_isEtalePresentation_perf_pull`,
  `perf_iff_forall_isEtalePresentation_perf_pull`: Lemma 3.5, `E` is perfect iff
  `Ls^*E` is perfect for some (every) étale presentation `s : U ⟶ X`.
* `perf_of_perf_pull_of_etale_surjective`: Lemma 3.5, second claim.
* `perf_pull`: Lemma 3.7, first claim, for perfectness (`Lf^*` preserves perfectness); the
  claim for pseudo-coherence is `Perfectness.isPseudoCoherent_pull`.
* `isPseudoCoherent_iff_isPseudoCoherent_pull`: Lemma 3.7, the Noetherian case, as
  an equivalence.
* `isPseudoCoherent_of_pull_of_flat_surjective`: Lemma 3.7, second claim.
* `exists_dbCoh_pull_iff_forall_dbCoh_pull`: Lemma 3.8.
* `perf_of_fibreBoundedSome`: Proposition 3.12, (5) ⇒ (1).
* `perf_of_perf_pull_of_flat_surjective`: Proposition 3.12, last claim.

## Implementation notes

The AxiomMath theorems used: `AlgebraicGeometry.Space.isPerfect_of_isEtaleCovering`
(Stacks 08G5, 04LX), `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback`
(Stacks 08H4),
`AlgebraicGeometry.Space.isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering`
(Stacks 0DL1),
`AlgebraicGeometry.Space.isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective`
(Stacks 03MQ) and `AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent_unconditional`
(Stacks 08JL).

Non-vacuity: `FourierMukai.Examples.nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull`,
`FourierMukai.Examples.nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull`.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, §3 (Lemmas 3.5, 3.7, 3.8, Proposition 3.12; Lemma 2.15).
* Stacks Project, Tags 03MQ, 04LX, 08G5, 08H4, 08JL, 0DL1.

## Tags

perfect complex, pseudo-coherent, étale local, fpqc descent, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Perfectness

open ZeroObject FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS}

/-! ### Lemma 3.5 -/

/-- **Lemma 3.5** (`lem:perf_pullback_characterize`), second claim ("Moreover"): for any algebraic
space `X`, any étale surjective morphism `s : U ⟶ X` and any `E ∈ D(X)`, if `Ls^*E` is perfect then
`E` is perfect.  The proof uses AxiomMath's `isPerfect_of_isEtaleCovering` (Stacks 08G5, 04LX).

Source statement: Moreover, for any algebraic space $X$, any \'{e}tale surjective morphism $s\colon
U \to X$ of algebraic spaces and any $E\in D(X)$, if $\mathbf{L}s^\ast E$ is perfect in $D(U)$, then
$E$ is perfect. -/
@[paper GL26 "lem:perf_pullback_characterize" "(second claim)"]
theorem perf_of_perf_pull_of_etale_surjective {U X : AlgebraicSpaces B S hS} (s : U ⟶ X)
    (hs : IsEtale B S hS s.hom) (hsurj : IsSurjective B S hS s.hom) (E : D B S hS X)
    (h : AlgebraicSpace.Perf U ((pull s).obj E)) : AlgebraicSpace.Perf X E :=
  perf_of_perf_pull_of_isEtale_of_isSurjective s hs
    hsurj E h

/-! ### Lemma 3.7 -/

/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), first claim, perfectness:
for every morphism `f : Y ⟶ X` of algebraic spaces and every perfect `E ∈ D(X)`, `Lf^*E` is perfect
(Stacks 08H6, `AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback`).

The source statement is quoted at `isPseudoCoherent_pull`. -/
@[paper GL26 "lem:pseudocoherence_affine_faithfully_flat_cover" "(first claim, perfectness)"]
theorem perf_pull {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS X}
    (hE : AlgebraicSpace.Perf X E) : AlgebraicSpace.Perf Y ((pull f).obj E) :=
  AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback f E hE

/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), second claim: for
`f : Y ⟶ X` flat, surjective and quasi-compact and `E ∈ D_qc(X)`, if `Lf^*E` is pseudo-coherent then
so is `E` (`Perfectness.isPseudoCoherent_of_isPseudoCoherent_pull`, by Stacks 0DL1 and
03MQ).

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces and $E\in D(X)$. [...]
Additionally, if $E\in D_{\operatorname{qc}}(X)$ and $f$ is flat, surjective and quasi-compact, then
$E$ is pseudocoherent whenever $\mathbf{L}f^\ast E$ is pseudocoherent.

Here `f : Y ⟶ X` is a morphism of algebraic spaces. -/
@[paper GL26 "lem:pseudocoherence_affine_faithfully_flat_cover" "(second claim)"]
theorem isPseudoCoherent_of_pull_of_flat_surjective {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (hqc : IsQuasiCompact B S hS f.hom)
    (E : D B S hS X) (hE : AlgebraicSpace.Dqc X E)
    (h : AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E)) :
    AlgebraicSpace.IsPseudoCoherent X E :=
  isPseudoCoherent_of_isPseudoCoherent_pull
    f hf hs hqc E hE h

/-! ### Lemma 3.8 -/

/-! ### Proposition 3.12, (5) ⇒ (1), and its last claim -/

/-- **Proposition 3.12, (5) ⇒ (1)** (`prop:perfectness4_some` ⇒ `prop:perfectness1`): for `X`
quasi-compact and `E ∈ D^b_qc(X)` pseudo-coherent, if every point of `X` has a representative `i`
with `Li^*E ∈ D^b_qc(Spec k)`, then `E` is perfect.  As in GL26: Lemma 3.8 gives (5) ⇒ (4), and (4)
⇒ (1) holds for quasi-compact `X` (`perf_of_fibreBounded`). -/
theorem perf_of_fibreBoundedSome {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) (h : FibreBoundedSome X E) : AlgebraicSpace.Perf X
      E := by
  refine perf_of_fibreBounded hXqc hE hpc fun x => ?_
  obtain ⟨i, hi, hib⟩ := h x.point
  exact ((exists_dbCoh_pull_iff_forall_dbCoh_pull x.point E hpc).1
    ⟨i, hi, hib,
      AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback i.hom E hpc⟩ x rfl).1

/-- **Proposition 3.12, last claim** (`prop:perfectness`): for a flat surjective morphism
`f : Y ⟶ X` of Noetherian algebraic spaces and `E ∈ D_qc(X)`, if `Lf^*E` is perfect, then `E` is
perfect.

Proof: `f` is quasi-compact (Stacks 073B), so `E` is pseudo-coherent by Lemma 3.7
(`isPseudoCoherent_iff_isPseudoCoherent_pull`).  The perfect complex `Lf^*E` on the
quasi-compact `Y` has bounded
cohomology (Proposition 3.12, (1) ⇒ (2), applied to `𝒪_Y`), so `E ∈ D^b_qc(X)` by Lemma 2.15
(`f` flat and surjective).  For `p ∈ |X|`, a point `q ∈ |Y|` with `f(q) = p` and a
representative `y` of `q` give the representative `f ∘ y` of `p`, and
`L(f ∘ y)^*E ≅ Ly^*Lf^*E ∈ D^b_qc(Spec k)` (Proposition 3.12, (1) ⇒ (4), on `Y`).  So (5) ⇒ (1)
(`perf_of_fibreBoundedSome`) shows that `E` is perfect.

Source statement: Lastly, let $f\colon Y \to X$ be a flat surjective morphism of Noetherian
algebraic spaces and $E\in D_{\operatorname{qc}}(X)$. If $\mathbf{L}f^\ast E\in
\operatorname{Perf}(Y)$, then $E\in \operatorname{Perf}(X)$. -/
@[paper GL26 "prop:perfectness" "(last claim)"]
theorem perf_of_perf_pull_of_flat_surjective (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y)
    (f : Y ⟶ X) (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X)
    (hE : AlgebraicSpace.Dqc X E) (h : AlgebraicSpace.Perf Y ((pull f).obj E)) : AlgebraicSpace.Perf
      X E := by
  have hpcY : AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E) :=
    RingedSite.isPseudoCoherent_of_isPerfect_general _ h
  have hpc : AlgebraicSpace.IsPseudoCoherent X E :=
    (isPseudoCoherent_iff_isPseudoCoherent_pull hZ hX
      hY f hf hs E hE).2 hpcY
  have hbY : Dbqc Y ((pull f).obj E) :=
    dbqc_of_iso ((smallEtaleDerivedTensorProduct B S hS Y).unitIso _)
      ((FourierMukai.Perfectness.hasFiniteFlatDimension_of_perf hY.1 h).2 _
        (dbqc_structureDerived Y))
  have hb : Dbqc X E := RelativelyPerfect.dbqc_of_dbqc_pull
    f hf hs hE hbY
  have hfibY : FibreBounded Y ((pull f).obj E) :=
    (perf_iff_fibreBounded hZ hY.1 hY.2.1 hbY hpcY).1 h
  refine perf_of_fibreBoundedSome hX.1 hb hpc fun p => ?_
  obtain ⟨Q, hQ⟩ := hs p
  obtain ⟨q, rfl⟩ := Quot.exists_rep Q
  let q' : Representative X := q.map B S hS Y.1 f.hom
  have hq' : q'.hom = Representative.hom q ≫ f := FieldValuedPoint.toSpace_map X f q
  exact ⟨q', hQ, dbqc_of_iso (eqToIso (congrArg (fun g => (pull g).obj E) hq') ≪≫
    ((BaseChange.pullComp B S hS (Representative.hom q) f).app E)).symm (hfibY q)⟩

end FourierMukai.Perfectness
