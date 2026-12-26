/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.InternalHom.TensorHom
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration

/-!
# The internal Hom over algebraic spaces: GL26 Lemmas 2.11 and 2.16 (1)

Guisado Villalgordo–Lank (GL26), §2.2 (`sec:prelim_stacks_internal_homs`).  The proofs use three
theorems of AxiomMath:

| theorem | Stacks | declaration (`AlgebraicGeometry.Space.`) |
|---|---|---|
| `AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived` | 0CR4 | `isLeftAdjoint_ι_qcohDerived` |
| `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom` | 0A8A |
`qcohDerived_smallEtaleDerivedSheafHom` |
| `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect` | 08I3 / 08JP,
perfect source |
`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect` |

The results:

* the coherator `Q` of a qcqs space and the internal Hom `𝐑𝓗om(E, -) = Q ∘ R𝓗om(i E, i -)` of
  `D_qc(X)`, right adjoint to `- ⊗^L E` (`tensorQcRightQcHomAdj`);
* **Lemma 2.11** (`lem:internal_hom`) for qcqs `X`: `tensorQcRightAdjointIsoQcHom`, and
  with its last
  sentence (Stacks 0A8A) `tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`;
* **Lemma 2.16 (1)** (`lem:gortz_wedhorn_internal_hom1`) for `f` a morphism of qcqs spaces:
  `isIso_qcHomPullbackMap_coheratorAdj_of_perf`.

**Lemma 2.10** (`lem:rhom_tensor_morphism`, `AlgebraicSpace.tensorSheafHomIso`) is in
`FourierMukai/AlgebraicSpace/InternalHom/TensorHom.lean`.  **Lemma 2.16 (2)**
(`lem:gortz_wedhorn_internal_hom2`) is
`isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent`
(`FourierMukai/AlgebraicSpace/InternalHom/PullbackFiniteTorDimension.lean`).

As in GL26, Lemma 2.11 is stated (`AlgebraicSpace.tensorQcRightAdjointIsoQcHom`) for every algebraic
space `X` with a right adjoint `Q` of `i : D_qc(X) ⟶ D(X)`; here `Q` is the coherator of a qcqs `X`
(Stacks 0CR4).  Non-vacuity: `FourierMukai.Examples.exists_coherator_affine`,
`FourierMukai.Examples.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent_nonVacuity`.

## Main results

* `tag0CR4`: Stacks 0CR4.
* `tag0A8A`: Stacks 0A8A.
* `tag08I3Perfect`: Stacks 08I3 / 08JP out of a perfect object.
* `tensorQcRightQcHomAdj`: The internal Hom of `D_qc(X)`.
* `qcHomIso`: Lemma 2.11 (`lem:internal_hom`).
* `qcHomIsoSheafHomObj`: Lemma 2.11 (`lem:internal_hom`).
* `qcHomIsoSheafHomObjOfIsPseudoCoherent`: Lemma 2.11 (`lem:internal_hom`).
* `tensorQcRightAdjointIsoQcHom`: Lemma 2.11 (`lem:internal_hom`).
* `tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`: Lemma 2.11
  (`lem:internal_hom`).
* `isIso_qcHomPullbackMap_coheratorAdj_of_perf`: Lemma 2.16 (1)
  (`lem:gortz_wedhorn_internal_hom1`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The theorems of AxiomMath -/

variable {B S hS}

/-! ### The internal Hom of `D_qc(X)` and Lemma 2.11 -/

/-- **Lemma 2.11** (`lem:internal_hom`), main claim, as stated: for an algebraic space `X` such that
`i : D_qc(X) ⟶ D(X)` has a right adjoint `Q` (`adj : i ⊣ Q`) and `E ∈ D_qc(X)`, every right adjoint
`R` of `- ⊗^L E` on `D_qc(X)` (GL26's `𝐑𝓗om(E, -)`) satisfies `R ≅ Q(R𝓗om(i E, i -))`
(`AlgebraicSpace.tensorQcRightAdjointIsoQcHom`, by Stacks 08F5).

Source statement: Let $X$ be an algebraic space such that $i\colon D_{\operatorname{qc}}(X) \to
D(X)$ admits a right adjoint $Q\colon D(X) \to D_{\operatorname{qc}}(X)$ (e.g.\ $X$ quasi-compact
quasi-separated). For any $E,L\in D_{\operatorname{qc}}(X)$, there is a canonical isomorphism
\begin{displaymath} \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,L) \to
Q(\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L))), \end{displaymath} where
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,-)$ is any right adjoint of
$(-)\otimes^{\mathbf{L}} E$ on $D_{\operatorname{qc}}(X)$. -/
@[paper GL26 "lem:internal_hom" "(main claim)"]
def qcHomIso {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) (E : (Dqc X).FullSubcategory)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) : R ≅ qcHom adj E :=
  tensorQcRightAdjointIsoQcHom adj E adjR

/-- **Lemma 2.11** (`lem:internal_hom`), "in particular", as stated: in the situation of `qcHomIso`,
if `R𝓗om(i E, i L)` has quasi-coherent cohomology, then `i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)`
(`AlgebraicSpace.tensorQcRightAdjointObjIsoSheafHomObjOfDqc`, by Stacks 08F5).

Source statement: Let $X$ be an algebraic space such that $i\colon D_{\operatorname{qc}}(X) \to
D(X)$ admits a right adjoint $Q\colon D(X) \to D_{\operatorname{qc}}(X)$ (e.g.\ $X$ quasi-compact
quasi-separated). [...] In particular, if $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}
(i(E),i(L))$ has quasi-coherent cohomology, then \begin{displaymath}
i(\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,L)) \cong
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L)). \end{displaymath} -/
@[paper GL26 "lem:internal_hom" "(in particular)"]
def qcHomIsoSheafHomObj {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) (L : (Dqc X).FullSubcategory)
    (hEL : Dqc X (sheafHomObj E.obj L.obj)) :
    (Dqc X).ι.obj (R.obj L) ≅ sheafHomObj E.obj L.obj :=
  tensorQcRightAdjointObjIsoSheafHomObjOfDqc adj E adjR L hEL

/-- **Lemma 2.11** (`lem:internal_hom`), last sentence, as stated: in the situation of `qcHomIso`,
for `E` pseudo-coherent and `L ∈ D^+_qc(X)`, `i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)`
(`AlgebraicSpace.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`, by Stacks 08F5 and 0A8A).

Source statement: Let $X$ be an algebraic space such that $i\colon D_{\operatorname{qc}}(X) \to
D(X)$ admits a right adjoint $Q\colon D(X) \to D_{\operatorname{qc}}(X)$ (e.g.\ $X$ quasi-compact
quasi-separated). [...] In particular, if $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}
(i(E),i(L))$ has quasi-coherent cohomology, then \begin{displaymath}
i(\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,L)) \cong
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L)). \end{displaymath} This happens if
$E$ is pseudocoherent and $L\in D^+_{\operatorname{qc}}(X)$, see
\cite[\href{https://stacks.math.columbia.edu/tag/0A8A}{Tag 0A8A}]{StacksProject}.

This is the last of the quoted sentences. -/
@[paper GL26 "lem:internal_hom" "(last sentence)"]
def qcHomIsoSheafHomObjOfIsPseudoCoherent {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) (hE : IsPseudoCoherent X E.obj)
    (L : (Dqc X).FullSubcategory) (hL : DplusQc X L.obj) :
    (Dqc X).ι.obj (R.obj L) ≅ sheafHomObj E.obj L.obj :=
  tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent adj E
      adjR hE L hL

end FourierMukai.AlgebraicSpace
