/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Conservative.Flat
public import FourierMukai.BaseChange.PullPush
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatSurjectiveMonomorphism
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.FpqcDescent

/-!
# GL26 Lemma 3.7: pullback and faithfully flat descent of pseudo-coherence

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26):

* **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`): let `f : Y ⟶ X` be a
  morphism of algebraic spaces and `E ∈ D(X)`.  If `E` is pseudo-coherent (resp. perfect), so is
  `Lf^*E`.  If moreover `E ∈ D_qc(X)` and `f` is flat, surjective and quasi-compact, then `E` is
  pseudo-coherent whenever `Lf^*E` is.  If moreover `X` and `Y` are Noetherian, then `E` is
  perfect whenever `Lf^*E` is.

The descent of perfectness for `X`, `Y` Noetherian is the last claim of Proposition 3.12
(`prop:perfectness`), `Perfectness.perf_of_perf_pull_of_flat_surjective`.

## Main results

What is proved here:

* `isPseudoCoherent_pull`, `perf_pull`: the first claim, both readings, for
  every morphism `f` of algebraic spaces and every `E ∈ D(X)` (Stacks 08H4 for spaces, 08H6).
* `isPseudoCoherent_of_pull_of_flat_surjective`: the second claim, descent of pseudo-coherence
  for `E ∈ D_qc(X)` and `f` flat, surjective and quasi-compact, as in GL26.
* `isPseudoCoherent_of_isPseudoCoherent_pull_of_isNoetherianSpace`: its special case for `f` flat
  and surjective between Noetherian spaces; `isPseudoCoherent_iff_isPseudoCoherent_pull`: that case
  as an equivalence.

## Implementation notes

### Proof

The first claim is AxiomMath's Stacks 08H4 for algebraic spaces
(`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback`) and 08H6
(`AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback`).  For the second claim, a flat
surjective quasi-compact `f` is a one-member fpqc covering
(`AlgebraicGeometry.Space.isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective`, Stacks 03MQ);
`m`-pseudo-coherence descends along fpqc coverings for objects of `D_QCoh`
(`AlgebraicGeometry.Space.isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering`, Stacks
0DL1), and pseudo-coherence is `m`-pseudo-coherence for every `m` (Stacks 08FU (2)).  For Noetherian
`X`, `Y`, the morphism `f` is quasi-compact because `Y` is quasi-compact and `X` quasi-separated
(Stacks 073B, `AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`).

### Formal statements

* "Faithfully flat" is flat and surjective (`IsFlatHom f ∧ IsSurjective B S hS f.hom`, Stacks
  03MK, 03ME), as in `FourierMukai/AlgebraicSpace/Conservative/Flat.lean`.  "Pseudo-coherent" is
  `IsPseudoCoherent X` (AxiomMath's pseudo-coherence on the small étale ringed site, Stacks 08FT),
  "perfect" is `Perf X`.

The proofs use AxiomMath's
`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering`,
`AlgebraicGeometry.Space.isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective`,
`AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`.

## References

* [GL26] Lemma 3.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03MQ, 073B, 08FT, 08FU, 08H4, 08H6,
  0DL1.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 3.7**, first claim, pseudo-coherent reading
(`lem:pseudocoherence_affine_faithfully_flat_cover`): `Lf^*` preserves pseudo-coherence, for
every morphism `f : Y ⟶ X` of algebraic spaces (Stacks 08H4 for spaces).

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces and $E\in D(X)$. If $E$ is
pseudocoherent (resp.\ $\operatorname{Perf}(X)$), then $\mathbf{L}f^\ast E$ is pseudocoherent
(resp.\ $\mathbf{L}f^\ast E\in \operatorname{Perf}(Y)$). -/
@[paper GL26
  "lem:pseudocoherence_affine_faithfully_flat_cover" "(first claim, pseudo-coherence)"]
theorem isPseudoCoherent_pull
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS X}
    (hE : AlgebraicSpace.IsPseudoCoherent X E) :
    AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E) :=
  AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback f E hE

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
so is `E`.  The proof is that of [GL26]: `{f}` is an fpqc covering (Stacks 03MQ), and
`m`-pseudo-coherence (Stacks 08FT, 08FU (2)) descends along it for every `m` (Stacks 0DL1).

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces and $E\in D(X)$. [...]
Additionally, if $E\in D_{\operatorname{qc}}(X)$ and $f$ is flat, surjective and quasi-compact, then
$E$ is pseudocoherent whenever $\mathbf{L}f^\ast E$ is pseudocoherent. -/
@[paper GL26 "lem:pseudocoherence_affine_faithfully_flat_cover" "(second claim)"]
theorem isPseudoCoherent_of_pull_of_flat_surjective {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (hqc : IsQuasiCompact B S hS f.hom)
    (E : D B S hS X) (hE : AlgebraicSpace.Dqc X E)
    (h : AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E)) :
    AlgebraicSpace.IsPseudoCoherent X E := by
  have hcov := AlgebraicGeometry.Space.isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective B
    S hS f (I := Unit) hqc hf hs
  refine (AlgebraicGeometry.RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom
    (smallEtaleRingedSite B S hS X.1 X.2) E).2 fun m ↦ ?_
  exact (AlgebraicGeometry.Space.isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering
    B S hS (fun _ : Unit ↦ f) hcov E hE m).2 fun _ ↦
    (AlgebraicGeometry.RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom
    (smallEtaleRingedSite B S hS Y.1 Y.2) _).1 h m

/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), second claim, the
Noetherian case: for a faithfully flat (flat and surjective) morphism `f : Y ⟶ X` of Noetherian
algebraic spaces and `E ∈ D_qc(X)`, if `Lf^*E` is pseudo-coherent then so is `E`.  Here `f` is
quasi-compact because `Y` is quasi-compact and `X` quasi-separated (Stacks 073B), so this is
`isPseudoCoherent_of_pull_of_flat_surjective`. -/
theorem isPseudoCoherent_of_isPseudoCoherent_pull_of_isNoetherianSpace
    {X Y : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y)
    (f : Y ⟶ X) (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X)
    (hE : Dqc X E) (h : AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E)) :
      AlgebraicSpace.IsPseudoCoherent X E :=
  isPseudoCoherent_of_pull_of_flat_surjective f hf hs
    ((AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) B.contains_terminal X.2
      hX.2.1 hY.1
      f.hom) E hE h

/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), pseudo-coherent reading,
as an equivalence: for a faithfully flat morphism `f : Y ⟶ X` of Noetherian algebraic spaces and
`E ∈ D_qc(X)`, `E` is pseudo-coherent iff `Lf^*E` is. -/
@[paper GL26 "lem:pseudocoherence_affine_faithfully_flat_cover" "Noetherian, as an equivalence"]
theorem isPseudoCoherent_iff_isPseudoCoherent_pull {X Y :
    AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (f : Y ⟶ X) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (hE : Dqc X E) :
    AlgebraicSpace.IsPseudoCoherent X E ↔ AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E) :=
  ⟨isPseudoCoherent_pull f,
    isPseudoCoherent_of_isPseudoCoherent_pull_of_isNoetherianSpace hX hY f hf
        hs E hE⟩

end FourierMukai.Perfectness
