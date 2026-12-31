/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.DualRelativelyPerfect
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Involution
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorUnit

/-!
# The adjunction `Rf_*(- ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)`

Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces.  If `E ∈ D_qc(Y)`
is `f`-quasi-perfect and pseudo-coherent, then there is an adjunction

`Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) : D_qc(Y) ⇄ D_qc(X) : E ⊗^L Lf^*(-)` ([GL26, Theorem 5.18]).

## Main definitions

* `pushTensorQcHomDualizingAdjPullTensor`: the adjunction, of functors `D_qc(Y) ⇄ D_qc(X)`:
  `tensorQcRight K₀ ⋙ pushQc f ⊣ pullQc f ⋙ tensorQc E`, `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`
  (`(qcHom adjY E).obj (dualizingQc f)`, the internal Hom of `D_qc(Y)` for a coherator `adjY`).  It
  gives the left adjoint of an integral transform (`transformLeftAdjOfPushTensorAdj`).
* `rhomUpperDualIso`: `𝐑𝓗om(K₀, f^×(-)) ≅ E ⊗^L Lf^*(-)`.

## Main results

* `isQuasiPerfect_qcHom_dualizing`: `𝐑𝓗om(E, f^×𝒪_X)` is `f`-quasi-perfect.

## Implementation notes

### Formal statements

"Morphism of quasi-compact quasi-separated algebraic spaces" is `IsQcqsHom f` (`Y` quasi-compact
quasi-separated, `X` quasi-separated, `f` quasi-compact and quasi-separated) together with `X`
quasi-compact.  `𝐑𝓗om` is the internal Hom of `D_qc(Y)` for a coherator `adjY` of `Y`, that is
`𝐑𝓗om = Q ∘ R𝓗om` for a right adjoint `Q` of `D_qc(Y) ⟶ D(Y)`.

### The proof

`Rf_*(- ⊗^L K₀)` has the right adjoint `𝐑𝓗om(K₀, f^×(-))`.  As `K₀` is `f`-quasi-perfect, this is
`𝐑𝓗om(K₀, f^×𝒪_X) ⊗^L Lf^*(-)`, and `𝐑𝓗om(K₀, f^×𝒪_X) ≅ E` because `E` is isomorphic to its double
dual.

### Non-vacuity

Examples for the hypotheses are
`DCAG.Examples.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`,
`DCAG.Examples.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`
(`FourierMukaiTheory/Examples/RelativelyQuasiPerfect/Preservation.lean`; an affine space, `f = 𝟙`,
`E = 0`).

## References

* [GL26] Lemma 5.10, Propositions 5.12 and 5.16, Theorem 5.18.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.RelativelyPerfect

open DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Preliminaries -/

/-- `f`-quasi-perfectness (Definition 5.1) is invariant under isomorphism. -/
theorem isQuasiPerfect_of_iso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} {E F : D B S hS Y}
    (e : E ≅ F) (h : IsQuasiPerfect f E) : IsQuasiPerfect f F :=
  isQuasiPerfect_iff.2 ⟨fun n ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e) (h.dqc n),
    fun P hP ↦ RingedSite.IsPerfect.of_iso _ (h.perf_push_tensorObj hP)
      ((push f).mapIso (((tensor Y).mapIso e).app P))⟩

/-! ### `𝐑𝓗om(E, f^×𝒪_X)` is `f`-quasi-perfect -/

section Main

/-- **`𝐑𝓗om(E, f^×𝒪_X)` is `f`-quasi-perfect**, for the internal Hom of `D_qc(Y)`: let `f : Y ⟶ X`
be a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect
and pseudo-coherent.  For the derived sheaf Hom this is
`isQuasiPerfect_sheafHomObj_upperTimes_of_perf` ([GL26, Lemma 5.10]); the two agree, `f^×𝒪_X` being
bounded below. -/
theorem isQuasiPerfect_qcHom_dualizing {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E.obj) :
    IsQuasiPerfect f ((qcHom adjY E).obj (dualizingQc f hf)).obj := by
  have hP : Perf X (structureQcObj X).obj := perf_structureObj X
  have hplus : DplusQc Y (dualizingQc f hf).obj :=
    dualizingQc_eq f hf ▸ dplusQc_upperTimes_obj_of_perf f hf hXqc (structureQcObj X) hP
  have h := isQuasiPerfect_sheafHomObj_upperTimes_of_perf f hf hXqc hE hEpc (structureQcObj X) hP
  rw [← dualizingQc_eq] at h
  exact isQuasiPerfect_of_iso
    (tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent adjY E
        (tensorQcRightQcHomAdj adjY E) hEpc
      (dualizingQc f hf) hplus).symm h

/-! ### The adjunction -/

/-- **`𝐑𝓗om(K₀, f^×(-)) ≅ E ⊗^L Lf^*(-)` on `D_qc`**, for `K₀ = 𝐑𝓗om(E, f^×𝒪_X)` and `E`
`f`-quasi-perfect and pseudo-coherent.  As `K₀` is `f`-quasi-perfect,
`𝐑𝓗om(K₀, f^×𝒪_X) ⊗^L Lf^*B ≅ 𝐑𝓗om(K₀, f^×B)`; this is followed by the inverse of
`ν : E ≅ 𝐑𝓗om(K₀, f^×𝒪_X)`. -/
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

as functors `D_qc(Y) ⇄ D_qc(X)`.  `𝐑𝓗om` is the internal Hom of `D_qc(Y)` for a coherator `adjY` of
`Y`.  The right adjoint `𝐑𝓗om(K₀, f^×(-))` of the first functor, `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`, is the
second one by `rhomUpperDualIso`.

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

end DCAG.RelativelyQuasiPerfect
