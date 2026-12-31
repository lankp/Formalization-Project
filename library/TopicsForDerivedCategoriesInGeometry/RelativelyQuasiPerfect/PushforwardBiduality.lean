/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Characterizations
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.CanonicalMorphism
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BidualityPush
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullback

/-!
# Biduality and pushforward on `D_qc`

For an algebraic space `X` and `A ∈ D_qc(X)`, the canonical morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)` of
`D_qc(X)`, its behaviour under `- ⊗^L P` for `P` perfect, and, for `f : Y ⟶ X` and `A = f^×L`, under
`Rf_*`.  They give that the canonical morphism is an isomorphism for `A = f^×𝒪_X` and `E`
`f`-quasi-perfect (`isIso_bidualNu_of_isQuasiPerfect`, [GL26, Proposition 5.16]).

## Main definitions

* `RelativelyQuasiPerfect.qcReflexMap`: the canonical morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)`, the case
  `𝐑𝓗om = Q ∘ R𝓗om(i -, i -)`, for a coherator `i ⊣ Q`, of `Reflexivity.qcReflexMapOfAdj`
  (`TopicsForDerivedCategoriesInGeometry/Reflexivity/Defs.lean`).
* `RelativelyQuasiPerfect.internalHomMap`: the contravariance of `𝐑𝓗om(-, L)`.
* `RelativelyQuasiPerfect.tensorQcRightAdjOfPerf`: `𝐑𝓗om(K, -) = - ⊗^L K^∨` for `K` perfect.

## Main results

* `exists_qcHom_tensor_iso`, `exists_qcHom_dual_tensor_iso`: `𝐑𝓗om(M ⊗^L P, A) ≅ P^∨ ⊗^L 𝐑𝓗om(M, A)`
  and `𝐑𝓗om(M, A) ⊗^L P ≅ 𝐑𝓗om(P^∨ ⊗^L M, A)` for `P` perfect.
* `exists_iso_tensorQcRight_map_qcReflexMap`: for `P` perfect, the canonical morphism of `E`
  tensored with `P` is the canonical morphism of `E ⊗^L P`, up to an isomorphism of the targets.
* `pushQcQcHomUpperTimesIsoOfAdj_evaluation`: the adjunct of the isomorphism
  `Rf_*𝐑𝓗om(E, f^×L) ≅ 𝐑𝓗om(Rf_*E, L)` of [GL26, Lemma 5.9] is the relative cup product, `Rf_*` of
  the evaluation and the counit of `Rf_* ⊣ f^×`.
* `pushQc_map_qcReflexMapOfAdj`: `Rf_*` of the canonical morphism of `M` into `f^×L`, followed by
  the isomorphisms of [GL26, Lemma 5.9], is the canonical morphism of `Rf_*M` into `L`.
* `isIso_qcReflexMapOfAdj_of_perf`: the canonical morphism of a perfect `E` into `𝒪_X` is an
  isomorphism.

## References

* [GL26], Lemma 5.9 and Proposition 5.16
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace DCAG.Duality DCAG.IntegralTransform
  DCAG.Mates DCAG.Reflexivity

/-- **The canonical morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)` of `D_qc(X)`** ([GL26, proof of
Proposition 5.16]) for the internal Hom `𝐑𝓗om = Q ∘ R𝓗om(i -, i -)` of a coherator
`adj : i ⊣ Q` (Lemma 2.11). -/
def qcReflexMap {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) (E A : (Dqc X).FullSubcategory) :
    E ⟶ (qcHom adj ((qcHom adj E).obj A)).obj A :=
  qcReflexMapOfAdj (tensorQcRightQcHomAdj adj E) A (tensorQcRightQcHomAdj adj _)

/-- `qcReflexMap` is `qcReflexMapOfAdj` for the internal Homs of the coherator. -/
theorem qcReflexMap_eq {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) (E A : (Dqc X).FullSubcategory) :
    qcReflexMap adj E A =
      qcReflexMapOfAdj (tensorQcRightQcHomAdj adj E) A (tensorQcRightQcHomAdj adj _) :=
  rfl

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-! ### The canonical morphism and `- ⊗^L P` -/

/-- The symmetry `braidQc` of `⊗^L` on `D_qc` is the braiding of the symmetric monoidal structure
`symmetricDqc` (both are the commutativity constraint of Stacks 0FPT). -/
theorem braidQc_hom_app {X : AlgebraicSpaces B S hS} (E M : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    letI := (symmetricDqc X).toBraidedCategory
    (braidQc E).hom.app M = (β_ E M).hom := by
  let _ := monoidalDqc X
  let _ := (symmetricDqc X).toBraidedCategory
  apply ObjectProperty.hom_ext
  exact (braidQc_hom_app_hom E M).trans (braiding_symmetricDqc E M).symm

/-! ### The contravariance of internal Homs -/

/-- **The contravariance of `𝐑𝓗om(-, L)`**: for `u : E ⟶ E'` in `D_qc(X)` and right adjoints
`H = 𝐑𝓗om(E, -)`, `H' = 𝐑𝓗om(E', -)` of `- ⊗^L E` and `- ⊗^L E'`, the morphism `H' ⟶ H` conjugate
to `- ⊗^L u`. -/
def internalHomMap {E E' : (Dqc X).FullSubcategory}
    {H H' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj : tensorQcRight E ⊣ H)
    (adj' : tensorQcRight E' ⊣ H') (u : E ⟶ E') : H' ⟶ H :=
  letI := monoidalDqc X
  conjugateEquiv adj' adj ((curriedTensor (Dqc X).FullSubcategory).flip.map u)

/-- The morphism `𝐑𝓗om(E', L) ⟶ 𝐑𝓗om(E, L)` induced by `u : E ⟶ E'` followed by the evaluation of
`𝐑𝓗om(E, L)` is `u` followed by the evaluation of `𝐑𝓗om(E', L)`. -/
theorem internalHomMap_evaluation {E E' : (Dqc X).FullSubcategory}
    {H H' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj : tensorQcRight E ⊣ H)
    (adj' : tensorQcRight E' ⊣ H') (u : E ⟶ E') (L : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    (internalHomMap adj adj' u).app L ▷ E ≫ adj.counit.app L =
      H'.obj L ◁ u ≫ adj'.counit.app L :=
  letI := monoidalDqc X
  conjugateEquiv_counit adj' adj ((curriedTensor (Dqc X).FullSubcategory).flip.map u) L

/-- The morphism of internal Homs that an isomorphism induces is an isomorphism. -/
instance {E E' : (Dqc X).FullSubcategory}
    {H H' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj : tensorQcRight E ⊣ H)
    (adj' : tensorQcRight E' ⊣ H') (u : E ⟶ E') [IsIso u] : IsIso (internalHomMap adj adj' u) :=
  letI := monoidalDqc X
  (conjugateIsoEquiv adj' adj
    ((curriedTensor (Dqc X).FullSubcategory).flip.mapIso (asIso u))).isIso_hom

/-! ### The first diagram -/

section Reflex

/-- For a right adjoint `H = 𝐑𝓗om(K, -)` of `- ⊗^L K` on `D_qc(X)`, the object `H L` with its
evaluation is an internal Hom from `K` to `L` for the monoidal structure of `D_qc(X)`. -/
theorem bijective_whiskerRight_comp_counit_tensorQcRight {K : (Dqc X).FullSubcategory}
    {H : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj : tensorQcRight K ⊣ H)
    (L T : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    Function.Bijective fun g : T ⟶ H.obj L ↦ g ▷ K ≫ adj.counit.app L :=
  letI := monoidalDqc X
  bijective_whiskerRight_comp_counit adj L T

/-- **The canonical morphism is the biduality morphism**: the canonical morphism tensored with
`𝐑𝓗om(E, A)` and followed by the evaluation of `𝐑𝓗om(𝐑𝓗om(E, A), A)` is the symmetry followed by
the evaluation of `𝐑𝓗om(E, A)`. -/
theorem qcReflexMapOfAdj_evaluation {E : (Dqc X).FullSubcategory}
    {H H' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj₁ : tensorQcRight E ⊣ H)
    (A : (Dqc X).FullSubcategory) (adj₂ : tensorQcRight (H.obj A) ⊣ H') :
    letI := monoidalDqc X
    letI := (symmetricDqc X).toBraidedCategory
    qcReflexMapOfAdj adj₁ A adj₂ ▷ H.obj A ≫ adj₂.counit.app A =
      (β_ E (H.obj A)).hom ≫ adj₁.counit.app A := by
  let _ := monoidalDqc X
  let _ := (symmetricDqc X).toBraidedCategory
  rw [← braidQc_hom_app]
  exact (adj₂.homEquiv_counit _ _ _).symm.trans (homEquiv_symm_qcReflexMapOfAdj _ _ _)

variable {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)

/-- `qcReflexMapOfAdj_evaluation` for the internal Hom of a coherator. -/
theorem qcReflexMap_evaluation (E A : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    letI := (symmetricDqc X).toBraidedCategory
    qcReflexMap adj E A ▷ (qcHom adj E).obj A ≫
        (tensorQcRightQcHomAdj adj ((qcHom adj E).obj A)).counit.app A =
      (β_ E ((qcHom adj E).obj A)).hom ≫ (tensorQcRightQcHomAdj adj E).counit.app A :=
  qcReflexMapOfAdj_evaluation (tensorQcRightQcHomAdj adj E) A (tensorQcRightQcHomAdj adj _)

/-- **`𝐑𝓗om(M ⊗^L P, A) ≅ P^∨ ⊗^L 𝐑𝓗om(M, A)`** for `P` perfect ([GL26, proof of
Proposition 5.16]), by tensor-Hom adjunction: `P` is dualizable with dual `P^∨ = R𝓗om(P, 𝒪_X)`
(`exactPairingDqc`, Stacks 08JJ, 0A8A and 0FPU). -/
theorem exists_qcHom_tensor_iso (M A P : (Dqc X).FullSubcategory) (hP : Perf X P.obj) :
    letI := monoidalDqc X
    letI := symmetricDqc X
    letI := exactPairingDqc P hP
    letI := BraidedCategory.exactPairing_swap P (dualQc P hP)
    ∃ φ : (qcHom adj (M ⊗ P)).obj A ≅ dualQc P hP ⊗ (qcHom adj M).obj A,
      φ.hom ▷ (M ⊗ P) ≫ (β_ (dualQc P hP ⊗ (qcHom adj M).obj A) (M ⊗ P)).hom ≫
        twistEvaluation ((β_ M ((qcHom adj M).obj A)).hom ≫
          (tensorQcRightQcHomAdj adj M).counit.app A) (dualQc P hP) P =
      (tensorQcRightQcHomAdj adj (M ⊗ P)).counit.app A :=
  letI := monoidalDqc X
  letI := symmetricDqc X
  letI := exactPairingDqc P hP
  letI := BraidedCategory.exactPairing_swap P (dualQc P hP)
  let ⟨φ, hφ⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective _ _
    (bijective_whiskerRight_comp_counit_tensorQcRight (tensorQcRightQcHomAdj adj (M ⊗ P)) A)
    (bijective_twistBidual (bijective_whiskerRight_comp_counit_tensorQcRight
      (tensorQcRightQcHomAdj adj M) A) (dualQc P hP) P)
  ⟨φ, by rw [hφ]⟩

/-- **`𝐑𝓗om(M, A) ⊗^L P ≅ 𝐑𝓗om(P^∨ ⊗^L M, A)`** for `P` perfect ([GL26, proof of
Proposition 5.16]), by tensor-Hom adjunction, `P^∨` being dualizable with dual `P`. -/
theorem exists_qcHom_dual_tensor_iso (M A P : (Dqc X).FullSubcategory) (hP : Perf X P.obj) :
    letI := monoidalDqc X
    letI := symmetricDqc X
    letI := exactPairingDqc P hP
    letI := BraidedCategory.exactPairing_swap P (dualQc P hP)
    ∃ ψ : (qcHom adj M).obj A ⊗ P ≅ (qcHom adj (dualQc P hP ⊗ M)).obj A,
      ψ.hom ▷ (dualQc P hP ⊗ M) ≫ (tensorQcRightQcHomAdj adj (dualQc P hP ⊗ M)).counit.app A =
        twistEvaluation ((tensorQcRightQcHomAdj adj M).counit.app A) (dualQc P hP) P :=
  letI := monoidalDqc X
  letI := symmetricDqc X
  letI := exactPairingDqc P hP
  letI := BraidedCategory.exactPairing_swap P (dualQc P hP)
  let ⟨ψ, hψ⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective _ _
    (bijective_twistEvaluation (bijective_whiskerRight_comp_counit_tensorQcRight
      (tensorQcRightQcHomAdj adj M) A) (dualQc P hP) P)
    (bijective_whiskerRight_comp_counit_tensorQcRight
      (tensorQcRightQcHomAdj adj (dualQc P hP ⊗ M)) A)
  ⟨ψ, by rw [hψ]⟩

/-- **The first diagram of [GL26, proof of Proposition 5.16]**: for `P` perfect, the canonical
morphism of `E` tensored with `P`, followed by the composite isomorphism

`𝐑𝓗om(𝐑𝓗om(E, A), A) ⊗^L P ≅ 𝐑𝓗om(P^∨ ⊗^L 𝐑𝓗om(E, A), A) ≅ 𝐑𝓗om(𝐑𝓗om(E ⊗^L P, A), A)`

of `exists_qcHom_dual_tensor_iso` and `𝐑𝓗om(-, A)` of `exists_qcHom_tensor_iso`, is the canonical
morphism of `E ⊗^L P`. -/
theorem exists_iso_tensorQcRight_map_qcReflexMap (E A P : (Dqc X).FullSubcategory)
    (hP : Perf X P.obj) :
    ∃ θ : (tensorQcRight P).obj ((qcHom adj ((qcHom adj E).obj A)).obj A) ≅
        (qcHom adj ((qcHom adj ((tensorQcRight P).obj E)).obj A)).obj A,
      (tensorQcRight P).map (qcReflexMap adj E A) ≫ θ.hom =
        qcReflexMap adj ((tensorQcRight P).obj E) A := by
  let _ := monoidalDqc X
  let _ := symmetricDqc X
  let _ := exactPairingDqc P hP
  let _ := BraidedCategory.exactPairing_swap P (dualQc P hP)
  obtain ⟨φ, hφ⟩ := exists_qcHom_tensor_iso adj E A P hP
  obtain ⟨ψ, hψ⟩ := exists_qcHom_dual_tensor_iso adj ((qcHom adj E).obj A) A P hP
  refine ⟨ψ ≪≫ (asIso (internalHomMap (tensorQcRightQcHomAdj adj _)
    (tensorQcRightQcHomAdj adj _) φ.hom)).app A, ?_⟩
  have key := whiskerRight_biduality_comp P (dualQc P hP)
    (bijective_whiskerRight_comp_counit_tensorQcRight (tensorQcRightQcHomAdj adj _) A) φ hφ ψ hψ
    (internalHomMap_evaluation _ _ φ.hom A) (qcReflexMap_evaluation adj E A)
    (by rw [qcReflexMap_evaluation])
  exact key

/-- **`𝐑𝓗om(K, -) = - ⊗^L K^∨` for `K` perfect** (Stacks 08JJ, 0A8A): `- ⊗^L K^∨` is right adjoint
to `- ⊗^L K` on `D_qc(X)`, `K` being dualizable with dual `K^∨ = R𝓗om(K, 𝒪_X)` (`exactPairingDqc`,
Mathlib's `tensorRightAdjunction`). -/
def tensorQcRightAdjOfPerf (K : (Dqc X).FullSubcategory) (hK : Perf X K.obj) :
    tensorQcRight K ⊣ tensorQcRight (dualQc K hK) :=
  letI := monoidalDqc X
  letI := exactPairingDqc K hK
  tensorRightAdjunction K (dualQc K hK)

/-- For `K` perfect, the dual `K^∨ = R𝓗om(K, 𝒪_X)` with the evaluation of `D(X)` is an internal Hom
from `K` to `𝒪_X` in `D_qc(X)` (Stacks 08J8, 0A8A). -/
theorem bijective_whiskerRight_comp_evalMap (K : (Dqc X).FullSubcategory) (hK : Perf X K.obj)
    (T : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    Function.Bijective fun g : T ⟶ dualQc K hK ↦
      g ▷ K ≫ (ObjectProperty.homMk (evalMap K.obj (structureQcObj X).obj) :
        dualQc K hK ⊗ K ⟶ structureQcObj X) := by
  let _ := monoidalDqc X
  have h : (fun g : T ⟶ dualQc K hK ↦
      g ▷ K ≫ (ObjectProperty.homMk (evalMap K.obj (structureQcObj X).obj) :
        dualQc K hK ⊗ K ⟶ structureQcObj X)) =
      ((Dqc X).fullyFaithfulι.homEquiv (X := T ⊗ K)).symm ∘
        ((tensorSheafHomAdj K.obj).homEquiv T.obj (structureQcObj X).obj).symm ∘
          (Dqc X).fullyFaithfulι.homEquiv := by
    funext g
    apply ObjectProperty.hom_ext
    let g' : T.obj ⟶ sheafHomObj K.obj (structureQcObj X).obj := g.hom
    have hg := Reflexivity.homEquiv_symm_eq g'
    rw [ObjectProperty.FullSubcategory.comp_hom, whiskerRight_monoidalDqc_hom]
    exact hg.symm
  rw [h]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp (Equiv.bijective _))

/-- **Perfect objects are reflexive** (Stacks 08JJ, 0A8A): for `E ∈ D_qc(X)` perfect, the canonical
morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, 𝒪_X), 𝒪_X)` is an isomorphism.  In `D(X)` this is
`isIso_reflexMap_of_perf` (AxiomMath's
`AlgebraicGeometry.RingedSite.isIso_derivedBidual_of_isPerfect`); the duals of perfect objects lie
in `D_qc(X)` and are the internal Homs there. -/
theorem isIso_qcReflexMapOfAdj_of_perf {E : (Dqc X).FullSubcategory} (hE : Perf X E.obj)
    {H H' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj₁ : tensorQcRight E ⊣ H)
    (adj₂ : tensorQcRight (H.obj (structureQcObj X)) ⊣ H') :
    IsIso (qcReflexMapOfAdj adj₁ (structureQcObj X) adj₂) := by
  let _ := monoidalDqc X
  let _ := symmetricDqc X
  let r : E.obj ⟶ (dualQc (dualQc E hE) (perf_dual hE)).obj :=
    reflexMap E.obj (structureQcObj X).obj
  let c : E ⟶ dualQc (dualQc E hE) (perf_dual hE) := ObjectProperty.homMk r
  have h : IsIso r := isIso_reflexMap_of_perf hE
  have : IsIso ((Dqc X).ι.map c) := h
  have : IsIso c := isIso_of_fully_faithful (Dqc X).ι c
  have hr : ((tensor X).map r).app (dualQc E hE).obj ≫
      evalMap (dualQc E hE).obj (structureQcObj X).obj =
      (braid E.obj (dualQc E hE).obj).hom ≫ evalMap E.obj (structureQcObj X).obj :=
    (Reflexivity.homEquiv_symm_eq (reflexMap E.obj (structureQcObj X).obj)).symm.trans
      (homEquiv_symm_reflexMap E.obj (structureQcObj X).obj)
  have hc : c ▷ dualQc E hE ≫
      (ObjectProperty.homMk (evalMap (dualQc E hE).obj (structureQcObj X).obj) :
        dualQc (dualQc E hE) (perf_dual hE) ⊗ dualQc E hE ⟶ structureQcObj X) =
      (β_ E (dualQc E hE)).hom ≫ (ObjectProperty.homMk (evalMap E.obj (structureQcObj X).obj) :
        dualQc E hE ⊗ E ⟶ structureQcObj X) := by
    rw [← braidQc_hom_app]
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom, whiskerRight_monoidalDqc_hom]
    exact hr.trans (congrArg (· ≫ evalMap E.obj (structureQcObj X).obj)
      (braidQc_hom_app_hom E (dualQc E hE)).symm)
  exact isIso_biduality_of_isIso (bijective_whiskerRight_comp_counit_tensorQcRight adj₁ _)
    (bijective_whiskerRight_comp_evalMap E hE)
    (bijective_whiskerRight_comp_counit_tensorQcRight adj₂ _)
    (bijective_whiskerRight_comp_evalMap (dualQc E hE) (perf_dual hE))
    (qcReflexMapOfAdj_evaluation adj₁ _ adj₂) hc

end Reflex

/-! ### The adjunct of the isomorphism `Rf_*𝐑𝓗om(E, f^×L) ≅ 𝐑𝓗om(Rf_*E, L)` -/

/-- The projection formula `projIsoQc` is the projection map of the symmetric monoidal functor
`Lf^*` with right adjoint `Rf_*`. -/
theorem projIsoQc_hom_app (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (E : (Dqc Y).FullSubcategory)
    (K : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    letI := monoidalDqc Y
    letI := (symmetricDqc X).toBraidedCategory
    letI := (symmetricDqc Y).toBraidedCategory
    letI := pullQcBraided f
    (projIsoQc f hfqc hfqs E).hom.app K =
      MonoidalProjectionFormula.projectionFormulaMap (pullQcPushQcAdj f hfqc hfqs) E K := by
  let _ := monoidalDqc X
  let _ := monoidalDqc Y
  let _ := (symmetricDqc X).toBraidedCategory
  let _ := (symmetricDqc Y).toBraidedCategory
  let _ := pullQcBraided f
  have h₁ : ((β_ K ((pushQc f hfqc hfqs).obj E)).hom).hom =
      ((tensorBraiding X).hom.app K.obj).app ((push f).obj E.obj) :=
    braiding_symmetricDqc K ((pushQc f hfqc hfqs).obj E)
  have h₂ : ((β_ ((pullQc f).obj K) E).inv).hom =
      ((tensorBraiding Y).hom.app E.obj).app ((pull f).obj K.obj) := by
    have h := @SymmetricCategory.braiding_swap_eq_inv_braiding _ _ _ (symmetricDqc Y)
      ((pullQc f).obj K) E
    rw [← h]
    exact braiding_symmetricDqc E ((pullQc f).obj K)
  rw [projectionFormulaMap_eq]
  apply ObjectProperty.hom_ext
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) h₁.symm (congrArg₂ (· ≫ ·)
    (projectionMapRight_hom f hfqc hfqs E K).symm (congrArg (push f).map h₂.symm)))
  exact projIsoQc_hom_app_hom f hfqc hfqs E K

/-- **The adjunct of the isomorphism of [GL26, Lemma 5.9]**, for any internal Homs
`RE = 𝐑𝓗om(E, -)` and `RF = 𝐑𝓗om(Rf_*E, -)`: the isomorphism `Rf_*𝐑𝓗om(E, f^×P) ≅ 𝐑𝓗om(Rf_*E, P)`
tensored with `Rf_*E` and followed by the evaluation is the relative cup product
`Rf_*𝐑𝓗om(E, f^×P) ⊗^L Rf_*E ⟶ Rf_*(𝐑𝓗om(E, f^×P) ⊗^L E)`, `Rf_*` of the evaluation, and the counit
`Rf_*f^×P ⟶ P`. -/
theorem pushQcQcHomUpperTimesIsoOfAdj_evaluation (hf : IsQcqsHom f)
    {E : (Dqc Y).FullSubcategory} {RE : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory}
    (adjE : tensorQcRight E ⊣ RE) {RF : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjF : tensorQcRight ((pushQc f hf.qc hf.qs).obj E) ⊣ RF) (P : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    letI := monoidalDqc Y
    letI := (symmetricDqc X).toBraidedCategory
    letI := (symmetricDqc Y).toBraidedCategory
    letI := pullQcBraided f
    (pushQcQcHomUpperTimesIsoOfAdj f hf E adjE adjF).hom.app P ▷ (pushQc f hf.qc hf.qs).obj E ≫
        adjF.counit.app P =
      pushPairing (pullQcPushQcAdj f hf.qc hf.qs) (RE.obj ((Duality.upperTimes f hf).obj P)) E ≫
        (pushQc f hf.qc hf.qs).map (adjE.counit.app ((Duality.upperTimes f hf).obj P)) ≫
        (Duality.upperTimesAdj f hf).counit.app P := by
  let _ := monoidalDqc X
  let _ := monoidalDqc Y
  let _ := (symmetricDqc X).toBraidedCategory
  let _ := (symmetricDqc Y).toBraidedCategory
  let _ := pullQcBraided f
  have h := conjugateEquiv_counit ((pullQcPushQcAdj f hf.qc hf.qs).comp
      (adjE.comp (Duality.upperTimesAdj f hf))) adjF (projIsoQc f hf.qc hf.qs E).hom P
  rw [pushQcQcHomUpperTimesIsoOfAdj_hom]
  refine Eq.trans h ?_
  rw [projIsoQc_hom_app, pushPairing_eq, Category.assoc]
  exact congrArg _ ((Adjunction.comp_counit_app ..).trans
    (congrArg (_ ≫ ·) (Adjunction.comp_counit_app ..)))

/-- **The second diagram of [GL26, proof of Proposition 5.16]**: for `M ∈ D_qc(Y)` and
`L ∈ D_qc(X)`, with `η` the isomorphism of [GL26, Lemma 5.9], the composite

`Rf_*M ⟶ Rf_*𝐑𝓗om(𝐑𝓗om(M, f^×L), f^×L) ⟶ 𝐑𝓗om(Rf_*𝐑𝓗om(M, f^×L), L) ⟶ 𝐑𝓗om(𝐑𝓗om(Rf_*M, L), L)`

of `Rf_*` of the canonical morphism, `η` for `𝐑𝓗om(M, f^×L)` and `𝐑𝓗om(η_M⁻¹, L)` is the canonical
morphism of `Rf_*M`.  The internal Homs of `D_qc(Y)` are those of a coherator `adjY`; those of
`D_qc(X)` are any right adjoints `R₁ = 𝐑𝓗om(Rf_*M, -)`, `R₂ = 𝐑𝓗om(R₁ L, -)` and
`R₃ = 𝐑𝓗om(Rf_*𝐑𝓗om(M, f^×L), -)`. -/
theorem pushQc_map_qcReflexMapOfAdj (hf : IsQcqsHom f)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (M : (Dqc Y).FullSubcategory) (L : (Dqc X).FullSubcategory)
    {R₁ R₂ R₃ : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adj₁ : tensorQcRight ((pushQc f hf.qc hf.qs).obj M) ⊣ R₁)
    (adj₂ : tensorQcRight (R₁.obj L) ⊣ R₂)
    (adj₃ : tensorQcRight ((pushQc f hf.qc hf.qs).obj
      ((qcHom adjY M).obj ((Duality.upperTimes f hf).obj L))) ⊣ R₃) :
    (pushQc f hf.qc hf.qs).map (qcReflexMap adjY M ((Duality.upperTimes f hf).obj L)) ≫
        (pushQcQcHomUpperTimesIsoOfAdj f hf _ (tensorQcRightQcHomAdj adjY
          ((qcHom adjY M).obj ((Duality.upperTimes f hf).obj L))) adj₃).hom.app L ≫
        (internalHomMap adj₂ adj₃ ((pushQcQcHomUpperTimesIsoOfAdj f hf M
          (tensorQcRightQcHomAdj adjY M) adj₁).app L).inv).app L =
      qcReflexMapOfAdj adj₁ L adj₂ := by
  let _ := monoidalDqc X
  let _ := monoidalDqc Y
  let _ := symmetricDqc X
  let _ := symmetricDqc Y
  let _ := pullQcBraided f
  exact map_biduality_comp (pullQcPushQcAdj f hf.qc hf.qs) (Duality.upperTimesAdj f hf)
    (e₁ := (tensorQcRightQcHomAdj adjY M).counit.app ((Duality.upperTimes f hf).obj L))
    (e₂ := (tensorQcRightQcHomAdj adjY _).counit.app ((Duality.upperTimes f hf).obj L))
    (n := adj₁.counit.app L) (q := adj₃.counit.app L)
    (bijective_whiskerRight_comp_counit_tensorQcRight adj₂ L)
    (by rw [qcReflexMap_evaluation])
    ((pushQcQcHomUpperTimesIsoOfAdj f hf M (tensorQcRightQcHomAdj adjY M) adj₁).app L)
    (by rw [Iso.app_hom, pushQcQcHomUpperTimesIsoOfAdj_evaluation])
    ((pushQcQcHomUpperTimesIsoOfAdj f hf _ (tensorQcRightQcHomAdj adjY _) adj₃).app L)
    (by rw [Iso.app_hom, pushQcQcHomUpperTimesIsoOfAdj_evaluation])
    (by rw [internalHomMap_evaluation]) (by rw [qcReflexMapOfAdj_evaluation])

end DCAG.RelativelyQuasiPerfect
