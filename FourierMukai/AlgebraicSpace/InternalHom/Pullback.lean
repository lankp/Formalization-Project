/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.Basic

/-!
# GL26 Lemma 2.16 (`lem:gortz_wedhorn_internal_hom`)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.2,
**Lemma 2.16** (`lem:gortz_wedhorn_internal_hom`): for a morphism `f : Y ⟶ X` of quasi-compact
quasi-separated algebraic spaces, the canonical morphism

`Lf^* 𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E, Lf^*G)`

(of internal Homs of `D_qc`) is an isomorphism if (1) `E ∈ Perf(X)` and `G ∈ D_qc(X)`, or (2) `E`
is pseudo-coherent, `G ∈ D^+_qc(X)` and `f` has finite Tor dimension.

## Main results

* `isIso_qcHomPullbackMap_of_isIso`: the reduction of [GL26, Lemma 2.16] to `ρ_f`: if `R𝓗om(E, G)`
  has quasi-coherent cohomology and `ρ_f` is invertible at `(E, G)`, the canonical morphism is an
  isomorphism.
* **`isIso_qcHomPullbackMap_of_perf`: case (1)**, from Stacks 0A8A
  (`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`) and Stacks 08I3 out of a perfect
  object (`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect`).
* `isIso_qcHomPullbackMap_coheratorAdj_of_perf`: case (1) with the coherators of Stacks 0CR4 for
  qcqs `X, Y`.
* `isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso`: case (2) given the invertibility of `ρ_f`
  at `(E, G)`.

## Implementation notes

### The canonical morphism

With coherators `adjX : i_X ⊣ Q_X`, `adjY : i_Y ⊣ Q_Y` and `𝐑𝓗om = Q ∘ R𝓗om ∘ (i × i)`
(`qcHom`, GL26 Lemma 2.11), the morphism `qcHomPullbackMap` is the map of `D_qc(Y)` adjoint (under
`i_Y ⊣ Q_Y`) to

`Lf^* i Q R𝓗om(E, G) ⟶ Lf^* R𝓗om(E, G) ⟶ R𝓗om(Lf^*E, Lf^*G)`,

the pullback of the counit followed by the map `ρ_f` of Stacks 08I3 / 08JF (AxiomMath's
`smallEtaleDerivedPullbackSheafHomMap`).  Its source lies in `D_qc(Y)` by Stacks 08F4
(`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`).  It is defined for
every pair `E, G ∈ D_qc(X)`; under the hypotheses of the lemma
it is the composite of GL26's square (`qcHomPullbackMap_comp_counit`), whose other three sides are
the isomorphisms of Lemma 2.11 and `ρ_f`.

### Case (2)

Case (2) needs `ρ_f` invertible for `E` pseudo-coherent, `G ∈ D^+_qc(X)` and `f` of finite Tor
dimension.  AxiomMath proves this for ringed spaces
(`isIso_derivedPullbackSheafHomMap_of_hasFiniteTorDimensionOverInverseImage`, Stacks 0GM7) and, over
algebraic spaces, for *affine* `f`
(`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom_of_isPseudoCoherent`) and in the
base-change form of Stacks 0DKI (3) (`geometricPointwiseBaseChange_sheafHom_of_isPseudoCoherent`).
The étale-local proof also needs AxiomMath's composition law for `ρ`
(`smallEtaleDerivedPullbackSheafHomMap_comp`), its invertibility along étale maps
(`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`) and the definition
`AlgebraicGeometry.Space.HasFiniteTorDimension`.  Case (2) is stated here under the hypothesis that
this map is invertible (`isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso`), and proved in
general (`isIso_sheafHomPullbackMap_of_hasFiniteTorDimension`); the statement as printed is
`AlgebraicSpace.isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent`.

The coherators are data (`adjX`, `adjY`), so the lemma holds for every `f : Y ⟶ X` for which they
exist.  The printed statement of part (1), for `X`, `Y` quasi-compact and quasi-separated, is the
case `isIso_qcHomPullbackMap_coheratorAdj_of_perf`.

## References

* [GL26] Lemmas 2.11 and 2.16.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F4, 08I3, 08JF, 0A8A, 0CR4, 0DKI,
  0GM7.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- **GL26's square in the proof of Lemma 2.16**: the canonical morphism followed by the counit
`i_Y Q_Y R𝓗om(Lf^*E, Lf^*G) ⟶ R𝓗om(Lf^*E, Lf^*G)` is the pullback of the counit of `X` followed
by `ρ_f`. -/
theorem qcHomPullbackMap_comp_counit (f : Y ⟶ X)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (E G : (Dqc X).FullSubcategory) :
    (Dqc Y).ι.map (qcHomPullbackMap f adjX adjY E G) ≫
        adjY.counit.app (sheafHomObj ((pull f).obj E.obj) ((pull f).obj G.obj)) =
      (pull f).map (adjX.counit.app (sheafHomObj E.obj G.obj)) ≫
        sheafHomPullbackMap f E.obj G.obj :=
  (adjY.homEquiv_counit (g := qcHomPullbackMap f adjX adjY E G)).symm.trans
    (Equiv.symm_apply_apply _ _)

/-- **The reduction of Lemma 2.16 to `ρ_f`**: if `R𝓗om(E, G)` has quasi-coherent cohomology
and `ρ_f` is invertible at `(E, G)`, the canonical morphism `Lf^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E, Lf^*G)`
is an isomorphism. -/
theorem isIso_qcHomPullbackMap_of_isIso (f : Y ⟶ X)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (E G : (Dqc X).FullSubcategory) (hEG : Dqc X (sheafHomObj E.obj G.obj))
    (hρ : IsIso (sheafHomPullbackMap f E.obj G.obj)) :
    IsIso (qcHomPullbackMap f adjX adjY E G) := by
  have h1 : IsIso (adjX.counit.app (sheafHomObj E.obj G.obj)) := isIso_counit_app_of_mem adjX hEG
  -- the target `R𝓗om(Lf^*E, Lf^*G)` is isomorphic to `Lf^*R𝓗om(E, G)`, which lies in `D_qc(Y)`
  have h2 : IsIso (adjY.counit.app (sheafHomObj ((pull f).obj E.obj) ((pull f).obj G.obj))) :=
    adjY.isIso_counit_app_of_iso (Y := ⟨(pull f).obj (sheafHomObj E.obj G.obj),
      AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f _ hEG⟩)
        (asIso (sheafHomPullbackMap f E.obj G.obj)).symm
  have h3 : IsIso ((Dqc Y).ι.map (qcHomPullbackMap f adjX adjY E G) ≫
      adjY.counit.app (sheafHomObj ((pull f).obj E.obj) ((pull f).obj G.obj))) := by
    rw [qcHomPullbackMap_comp_counit f adjX adjY E G]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso (pull f) _) hρ
  have := @IsIso.of_isIso_comp_right _ _ _ _ _
    ((Dqc Y).ι.map (qcHomPullbackMap f adjX adjY E G))
    (adjY.counit.app (sheafHomObj ((pull f).obj E.obj) ((pull f).obj G.obj))) h2 h3
  exact (ObjectProperty.fullyFaithfulι (Dqc Y)).isIso_of_isIso_map _

/-- **Lemma 2.16 (1)** (`lem:gortz_wedhorn_internal_hom`, `lem:gortz_wedhorn_internal_hom1`).  Let
`f : Y ⟶ X` be a morphism of algebraic spaces with coherators `adjX`, `adjY` (they exist for `X`,
`Y` quasi-compact and quasi-separated, Stacks 0CR4; `isIso_qcHomPullbackMap_coheratorAdj_of_perf`).
For `E ∈ Perf(X)` and `G ∈ D_qc(X)`, the canonical morphism `Lf^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E, Lf^*G)` is
an isomorphism. -/
theorem isIso_qcHomPullbackMap_of_perf
    (f : Y ⟶ X)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (E G : (Dqc X).FullSubcategory) (hE : Perf X E.obj) :
    IsIso (qcHomPullbackMap f adjX adjY E G) :=
  isIso_qcHomPullbackMap_of_isIso f adjX adjY E G
    (sheafHomObj_mem_Dqc_of_perfect hE G.property)
      (AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect f E.obj hE
      G.obj)

/-- **Lemma 2.16 (1)** (`lem:gortz_wedhorn_internal_hom1`) in GL26's setting: for
`f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces, with the coherators of
Stacks 0CR4 (`coheratorAdj`), `E ∈ Perf(X)` and `G ∈ D_qc(X)`, the canonical morphism
`Lf^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E, Lf^*G)` is an isomorphism.

Source statement: Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. The canonical morphism \begin{displaymath} \mathbf{L}f^\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,G) \to \operatorname{\mathbf{R}\mathcal{H}\!
\mathit{om}}(\mathbf{L}f^\ast E, \mathbf{L}f^\ast G) \end{displaymath} is an isomorphism if any of
the following hold: (1) $E \in \operatorname{Perf}(X)$ and $G\in D_{\operatorname{qc}}(X)$ -/
@[paper GL26 "lem:gortz_wedhorn_internal_hom" "(1)"]
theorem isIso_qcHomPullbackMap_coheratorAdj_of_perf
    (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (E G : (Dqc X).FullSubcategory) (hE : Perf X E.obj) :
    IsIso (qcHomPullbackMap f (coheratorAdj X hXqc hXqs)
      (coheratorAdj Y hYqc hYqs) E G) :=
  isIso_qcHomPullbackMap_of_perf f _ _ E G hE

/-- **Lemma 2.16 (2)** (`lem:gortz_wedhorn_internal_hom2`), conditional on `ρ_f`: for `E`
pseudo-coherent and `G ∈ D^+_qc(X)` (Stacks 0A8A puts `R𝓗om(E, G)` in `D_qc(X)`), the canonical
morphism is an isomorphism as soon as `ρ_f` is invertible at `(E, G)`.  Case (2) itself, for `f` of
finite Tor dimension, is
`AlgebraicSpace.isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent`. -/
theorem isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso
    (f : Y ⟶ X)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (E G : (Dqc X).FullSubcategory) (hE : IsPseudoCoherent X E.obj) (hG : DplusQc X G.obj)
    (hρ : IsIso (sheafHomPullbackMap f E.obj G.obj)) :
    IsIso (qcHomPullbackMap f adjX adjY E G) :=
  isIso_qcHomPullbackMap_of_isIso f adjX adjY E G
    (sheafHomObj_mem_Dqc_of_isPseudoCoherent hE hG) hρ

end FourierMukai.AlgebraicSpace
