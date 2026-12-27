/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.RelativelyQuasiPerfect.DualRelativelyPerfect
public import FourierMukai.RelativelyQuasiPerfect.Involution
public import FourierMukai.RelativelyQuasiPerfect.TensorUnit
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.StructureSheafPerfect

/-!
# GL26 Theorem 5.18: the adjunction `Rf_*(- ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`), **Theorem 5.18** (`thm:adjoint_dqc_for_f-quasi-perfect`): let
`f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces.  If `E ∈ D_qc(Y)` is
`f`-quasi-perfect and pseudo-coherent, then there is an adjunction

`Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) : D_qc(Y) ⇄ D_qc(X) : E ⊗^L Lf^*(-)`.

## Main definitions

* `pushTensorQcHomDualizingAdjPullTensor`: **Theorem 5.18**, from theorems of AxiomMath, as an
  adjunction of functors `D_qc(Y) ⇄ D_qc(X)`: `tensorQcRight K₀ ⋙ pushQc f ⊣ pullQc f ⋙ tensorQc E`,
  `K₀ = 𝐑𝓗om(E, f^×𝒪_X)` (`(qcHom adjY E).obj (dualizingQc f)`, the internal Hom of `D_qc(Y)` for a
  coherator `adjY`).  It is the adjunction used in `transformLeftAdjOfPushTensorAdj` and
  `baseChangeTransformLeftAdjOfPushTensorAdj` (`FourierMukai/BaseChange/Adjoints/Transform.lean`).
* `rhomUpperDualIso`: `𝐑𝓗om(K₀, f^×(-)) ≅ E ⊗^L Lf^*(-)`.

## Main results

* `isQuasiPerfect_qcHom_dualizing`: `𝐑𝓗om(E, f^×𝒪_X)` is `f`-quasi-perfect (Lemma 5.10,
  `lem:Ballard_relative_perf_implies_dual_is_such`, at `P = 𝒪_X`, read through Lemma 2.11).
* `perf_structureObj`: `𝒪_X` is a perfect object of `D(𝒪_X)` (AxiomMath's
  `isPerfect_derivedStructureSheaf`); `isQuasiPerfect_of_iso`.

## Implementation notes

### Proof

The natural isomorphisms `Hom(A, E ⊗^L Lf^*G) ≅ Hom(Rf_*(A ⊗^L K₀), G)`, in four steps, are written
as isomorphisms of right adjoints: with `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`,

`Rf_*(- ⊗^L K₀) ⊣ 𝐑𝓗om(K₀, f^×(-))`           (tensor/hom and `Rf_* ⊣ f^×`, `pushTensorQcHomAdj`)
`𝐑𝓗om(K₀, f^×G) ≅ 𝐑𝓗om(K₀, f^×𝒪_X) ⊗^L Lf^*G`  (Proposition 5.12 for `K₀`, which is
                                                `f`-quasi-perfect by Lemma 5.10)
`≅ E ⊗^L Lf^*G`                                 (Proposition 5.16: `ν : E ≅ 𝐑𝓗om(K₀, f^×𝒪_X)`).

### Formal statements

"Morphism of quasi-compact quasi-separated algebraic spaces" is `IsQcqsHom f` (the hypotheses
of Stacks 0E55: `Y` quasi-compact quasi-separated, `X` quasi-separated, `f` quasi-compact and
quasi-separated) together with `X` quasi-compact.  `𝐑𝓗om` is the internal Hom of `D_qc(Y)` for a
coherator `adjY` of `Y` (Lemma 2.11).

The proofs use Propositions 5.12 and 5.16, Lemma 5.10 and AxiomMath's
`RingedSite.isPerfect_derivedStructureSheaf`.

### Non-vacuity

The hypotheses are those of Lemma 5.10 together with a coherator of `Y`:
`FourierMukai.Examples.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`,
`FourierMukai.Examples.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`
(`FourierMukaiExamples/RelativelyQuasiPerfect/Preservation.lean`; an affine space, `f = 𝟙`, `E =
0`).

## References

* [GL26] Theorem 5.18, Lemma 5.10.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08G5, 0E55.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

open FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Preliminaries -/

/-- **`𝒪_X` is a perfect object of `D(𝒪_X)`** (Stacks 08G5; AxiomMath's
`RingedSite.isPerfect_derivedStructureSheaf` on the small étale site of `X`). -/
theorem perf_structureObj (X : AlgebraicSpaces B S hS) : Perf X
    (IntegralTransform.structureObj X) := by
  have h := RingedSite.isPerfect_derivedStructureSheaf (smallEtaleRingedSite B S hS X.1 X.2)
  rwa [RingedSite.derivedStructureSheaf_eq_singleFunctor_obj] at h

/-- `f`-quasi-perfectness (Definition 5.1) is invariant under isomorphism. -/
theorem isQuasiPerfect_of_iso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} {E F : D B S hS Y}
    (e : E ≅ F) (h : IsQuasiPerfect f E) : IsQuasiPerfect f F :=
  isQuasiPerfect_iff.2 ⟨fun n ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e) (h.dqc n),
    fun P hP ↦ RingedSite.IsPerfect.of_iso _ (h.perf_push_tensorObj hP)
      ((push f).mapIso (((tensor Y).mapIso e).app P))⟩

/-! ### `𝐑𝓗om(E, f^×𝒪_X)` is `f`-quasi-perfect -/

section Main

/-- **`𝐑𝓗om(E, f^×𝒪_X)` is `f`-quasi-perfect** (GL26 Lemma 5.10,
`lem:Ballard_relative_perf_implies_dual_is_such`, at `P = 𝒪_X`), for the internal Hom of
`D_qc(Y)`: let `f : Y ⟶ X` be as in Stacks 0E55 with `X` quasi-compact and `E ∈ D_qc(Y)`
`f`-quasi-perfect and pseudo-coherent.  Lemma 5.10 is stated for the derived sheaf Hom; the two
agree by Lemma 2.11, `f^×𝒪_X` being bounded below. -/
theorem isQuasiPerfect_qcHom_dualizing {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E.obj) :
    IsQuasiPerfect f ((qcHom adjY E).obj (dualizingQc f hf)).obj := by
  have hP : Perf X (structureQcObj X).obj := perf_structureObj X
  have hplus : DplusQc Y (dualizingQc f hf).obj :=
    dualizingQc_eq f hf ▸ dplusQc_upperTimes_obj_of_perf f hf hXqc (structureQcObj X) hP
  exact isQuasiPerfect_of_iso
    (tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent adjY E
        (tensorQcRightQcHomAdj adjY E) hEpc
      (dualizingQc f hf) hplus).symm
    (isQuasiPerfect_sheafHomObj_upperTimes_of_perf
        f hf hXqc
      hE hEpc (structureQcObj X) hP)

/-! ### Theorem 5.18 -/

/-- **`𝐑𝓗om(K₀, f^×(-)) ≅ E ⊗^L Lf^*(-)` on `D_qc`**, for `K₀ = 𝐑𝓗om(E, f^×𝒪_X)` and `E`
`f`-quasi-perfect and pseudo-coherent: Proposition 5.12 for the `f`-quasi-perfect `K₀` at
`G = 𝒪_X`, then the inverse of `ν : E ≅ 𝐑𝓗om(K₀, f^×𝒪_X)` (Proposition 5.16).  Used for
Theorem 5.18. -/
def rhomUpperDualIso {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E.obj) :
    upperTimes f hf ⋙
        qcHom adjY ((qcHom adjY E).obj (dualizingQc f hf)) ≅
      pullQc f ⋙ tensorQc E :=
  have h512 := isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom
    f hf hXqc adjY
    (coheratorAdj X hXqc hf.tgtQs)
    ((qcHom adjY E).obj (dualizingQc f hf))
    (isQuasiPerfect_qcHom_dualizing
      f hf hXqc adjY E hE hEpc) (structureQcObj X)
  have hν := isIso_bidualNu_of_isQuasiPerfect f hf adjY E hE
  (qcHomUpperTimesIso f adjY
      ((qcHom adjY E).obj (dualizingQc f hf))
      (fun A ↦ by rw [← tensorComparisonQcNatTrans_app]; infer_instance)).symm ≪≫
    isoWhiskerLeft (pullQc f) (tensorQcMapIso (@asIso _ _ _ _ _ hν).symm)

/-- **Theorem 5.18** (`thm:adjoint_dqc_for_f-quasi-perfect`).  Let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces (`IsQcqsHom`, `X` quasi-compact) and `E ∈ D_qc(Y)`
`f`-quasi-perfect and pseudo-coherent.  Then

`Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)`

as functors `D_qc(Y) ⇄ D_qc(X)`.  `𝐑𝓗om` is the internal Hom of `D_qc(Y)` for a coherator `adjY`
of `Y`.  Proof: `pushTensorQcHomAdj` for `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`, with its right adjoint
`𝐑𝓗om(K₀, f^×(-))` replaced by `E ⊗^L Lf^*(-)` (`rhomUpperDualIso`: Propositions 5.12, 5.16,
Lemma 5.10).

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect and pseudocoherent, then there
exists an adjunction \begin{displaymath} \mathbf{R} f_\ast ( (-) \otimes^{\mathbf{L}}
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, f^\times \mathcal{O}_{X}) )\colon
D_{\operatorname{qc}}(Y) \leftrightarrows D_{\operatorname{qc}}(X)\colon E \otimes^{\mathbf{L}}
\mathbf{L}f^\ast (-). \end{displaymath} -/
@[paper GL26 "thm:adjoint_dqc_for_f-quasi-perfect"]
def pushTensorQcHomDualizingAdjPullTensor {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom
    f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E.obj) :
    tensorQcRight ((qcHom adjY E).obj (dualizingQc f hf)) ⋙
        pushQc f hf.qc hf.qs ⊣ pullQc f ⋙ tensorQc E :=
  (pushTensorQcHomAdj f hf adjY
      ((qcHom adjY E).obj (dualizingQc f hf))).ofNatIsoRight
    (rhomUpperDualIso
      f hf hXqc adjY E hE hEpc)

end Main

end FourierMukai.RelativelyQuasiPerfect
