/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Defs
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RelativeDual
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Adjoint

/-!
# Adjoints of integral transforms on `D_qc`: GL26 Proposition 9.3, Lemma 9.5, Proposition 9.6

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`): **Proposition 9.3** (`prop:right_adjoint_pullback`),
**Lemma 9.5** (`lem:left_adjoint`) and **Proposition 9.6** (`prop:left_adjoint_pullback`), in
factorized form: the adjunctions are constructed from the conclusions of the results their
proofs quote, which are explicit premises.

## Main definitions

* `transformAdj`: `Φ_K ⊣ R(p₁)_* 𝐑𝓗om(K, p₂^×(-))`, the composite of `L(p₁)^* ⊣ R(p₁)_*`,
  `- ⊗^L K ⊣ 𝐑𝓗om(K, -)` and `R(p₂)_* ⊣ p₂^×` ([GL26, Proposition 9.3]).  No premise.
* `transformAdjOfIso`: if the canonical morphism of Proposition 5.12 for `(p₂, K)` at `G = 𝒪`
  is invertible at every `A` (so that `𝐑𝓗om(K, p₂^×𝒪) ⊗^L L(p₂)^*A ≅ 𝐑𝓗om(K, p₂^×A)`,
  `RelativelyQuasiPerfect.qcHomUpperTimesIso`), then, for every `K' ≅ 𝐑𝓗om(K, p₂^×𝒪)`,
  `Φ_K ⊣ (A ↦ R(p₁)_*(K' ⊗^L L(p₂)^*A))`.
* **`baseChangeTransformAdjOfIsIso`: Proposition 9.3**, from Lemma 9.2 for `K` (`h92`: the morphism
  `θ_K` of
  `RelativeDual.lean` is invertible) and Proposition 5.12 for `(q₂, L(t')^*K)` at `G = 𝒪`
  (`h512`): `Φ_{L(t')^*K} ⊣ (A ↦ R(q₁)_*(L(t')^*K' ⊗^L L(q₂)^*A))` with
  `K' = 𝐑𝓗om(K, p₂^×𝒪_{Y₂})`, the right adjoint being `Φ_{L(t')^*K'}`.
* `transformLeftAdjOfIso`, **`transformLeftAdjOfPushTensorAdj`: Lemma 9.5**, from the adjunction of
  Theorem 5.18
  (`thm:adjoint_dqc_for_f-quasi-perfect`) for `(p₁, K)` (`adj518`):
  `(E ↦ R(p₁)_*(L(p₂)^*E ⊗^L K')) ⊣ (G ↦ R(p₂)_*(K ⊗^L L(p₁)^*G))` with
  `K' = 𝐑𝓗om(K, p₁^×𝒪)`: the left adjoint of `Φ_K` is `Φ_{K'}`.
* **`transformLeftAdj`: Lemma 9.5**, for `K` pseudo-coherent and `p₁`-quasi-perfect:
  `transformLeftAdjOfPushTensorAdj` with
  `RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor`.
* **`baseChangeTransformLeftAdjOfPushTensorAdj`: Proposition 9.6**, from Lemma 9.2 for `K` (`h92`)
  and the adjunction of
  Theorem 5.18 for `(q₁, L(t')^*K)` (`adj518`): `Φ_{L(t')^*K'} ⊣ Φ_{L(t')^*K}` with
  `K' = 𝐑𝓗om(K, p₁^×𝒪_{Y₁})`.
* **`baseChangeTransformLeftAdjOfIsIso`: Proposition 9.6 from Lemma 9.2 alone** (`h92`), for
  `L(t')^*K` pseudo-coherent and `q₁`-quasi-perfect: `baseChangeTransformLeftAdjOfPushTensorAdj`
  with `RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor`.

## Implementation notes

### Setting

For morphisms `p₁ : Z ⟶ Y₁`, `p₂ : Z ⟶ Y₂` of algebraic spaces and `K ∈ D_qc(Z)`,

`transform p₁ p₂ K : D_qc(Y₁) ⥤ D_qc(Y₂)`, `E ↦ R(p₂)_*(L(p₁)^*E ⊗^L K)`,

is the integral transform `Φ_K` of GL26 Setup 2.20 (`setup:fm_cube_pullback`) for `Z = Y₁ ×_S Y₂`
and its projections `p₁`, `p₂`; after base change, `Z = Y₁ ×_S Y₂ ×_S T`, the projections are the
`q₁`, `q₂` of the setup and the kernel is `L(t')^*K`.

### The hypotheses `h92`, `h512` and `adj518`

* `h92` is the conclusion of Lemma 9.2 (`lem:base_change_relative_dualizing_complex`) for `K`,
  which is `isIso_relativeDualBaseChange` (`RelativeDualizingBaseChange.lean`).
* `h512` is the conclusion of Proposition 5.12 at `G = 𝒪`, which is
  `RelativelyQuasiPerfect.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom` for a
  quasi-perfect kernel.
* `adj518` is the adjunction of Theorem 5.18, which is
  `RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor` for a pseudo-coherent quasi-perfect
  kernel; `transformLeftAdj` and `baseChangeTransformLeftAdjOfIsIso` use it.

The geometric hypotheses of GL26 (Noetherian spaces, `f₁`, `f₂` proper and flat, `t` quasi-affine,
`K` pseudo-coherent and relatively perfect) enter only through these three.  The results with GL26's
hypotheses, and with the clauses that `K'` is bounded and pseudo-coherent, respectively in
`D^b_coh`, are in `AdjointKernel.lean`.

### Formal statements

* `f^×` is written for `f^!` (`f` proper, Lemma 2.22).
* The order of the factors of `⊗^L` is the one of GL26's displayed formulas in each proof:
  `Φ_K(E) = R(p₂)_*(L(p₁)^*E ⊗ K)` on the left adjoint side of 9.3 and
  `R(p₂)_*(K ⊗ L(p₁)^*G)` in 9.5; passing between the two orders is the symmetry of `⊗^L`
  (`Mates.symmetricDqc`), not inserted here.

The proofs use AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`,
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`; for `transformLeftAdj` and
`baseChangeTransformLeftAdjOfIsIso`, those of
`RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor`.

### Non-vacuity

`transformAdj` has no premise beyond data that exist for quasi-compact quasi-separated spaces
(`FourierMukaiTheory/Examples/BaseChange/RelativeDual.lean`).  The premises `h92`, `h512` are
statements of
GL26; `h92` is `isIso_relativeDualBaseChange`, and the proved instances
of `h512` are listed above.  The hypotheses of `transformLeftAdj` are those of Theorem 5.18
(`DCAG.Examples.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`: `p₁ = 𝟙`,
`K = 0`).

## References

* [GL26] Proposition 9.3, Lemmas 5.7 and 9.5, Setup 2.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08H4, 0E55.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

open DCAG.Duality DCAG.IntegralTransform DCAG.Mates
  DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {Z Y₁ Y₂ : AlgebraicSpaces B S hS} (p₁ : Z ⟶ Y₁) (p₂ : Z ⟶ Y₂)

/-- **`Φ_K ⊣ R(p₁)_* 𝐑𝓗om(K, p₂^×(-))`** on `D_qc` (GL26, proof of Proposition 9.3,
`prop:right_adjoint_pullback`): the composite of `L(p₁)^* ⊣ R(p₁)_*`, `- ⊗^L K ⊣ 𝐑𝓗om(K, -)`
and `R(p₂)_* ⊣ p₂^×`. -/
def transformAdj (hp₁qc : IsQuasiCompact B S hS p₁.hom) (hp₁qs : IsQuasiSeparated B S hS p₁.hom)
    (hp₂ : IsQcqsHom p₂) {Q : D B S hS Z ⥤ (Dqc Z).FullSubcategory} (adjZ : (Dqc Z).ι ⊣ Q)
    (K : (Dqc Z).FullSubcategory) :
    transform p₁ p₂ hp₂.qc hp₂.qs K ⊣
      Duality.upperTimes p₂ hp₂ ⋙ qcHom adjZ K ⋙ pushQc p₁ hp₁qc hp₁qs :=
  (pullQcPushQcAdj p₁ hp₁qc hp₁qs).comp
    ((tensorQcRightQcHomAdj adjZ K).comp (Duality.upperTimesAdj p₂ hp₂))

variable {hp₂ : IsQcqsHom p₂} {Q : D B S hS Z ⥤ (Dqc Z).FullSubcategory}
  (adjZ : (Dqc Z).ι ⊣ Q) (K : (Dqc Z).FullSubcategory)

/-- **The right adjoint of `Φ_K` as an integral transform**: if Proposition 5.12 holds for
`(p₂, K)` at `G = 𝒪` (`h512`) and `K' ≅ 𝐑𝓗om(K, p₂^×𝒪)`, then
`Φ_K ⊣ (A ↦ R(p₁)_*(K' ⊗^L L(p₂)^*A))` on `D_qc`. -/
def transformAdjOfIso (hp₁qc : IsQuasiCompact B S hS p₁.hom)
    (hp₁qs : IsQuasiSeparated B S hS p₁.hom)
    (h512 : ∀ A : (Dqc Y₂).FullSubcategory, IsIso (tensorComparisonQc
      p₂ hp₂ adjZ K (structureQcObj Y₂) A))
    (K' : (Dqc Z).FullSubcategory)
    (e : K' ≅ (qcHom adjZ K).obj ((Duality.upperTimes p₂ hp₂).obj (structureQcObj Y₂))) :
    transform p₁ p₂ hp₂.qc hp₂.qs K ⊣
      pullQc p₂ ⋙ tensorQc K' ⋙ pushQc p₁ hp₁qc hp₁qs :=
  (transformAdj p₁ p₂ hp₁qc hp₁qs hp₂ adjZ K).ofNatIsoRight
    (isoWhiskerRight ((qcHomUpperTimesIso p₂ adjZ K
        h512).symm ≪≫ isoWhiskerLeft (pullQc p₂)
          (tensorQcMapIso e.symm)) (pushQc p₁ hp₁qc hp₁qs))

/-- **The left adjoint of an integral transform** (GL26, proof of Lemma 9.5): from an
adjunction `R(p₁)_*(- ⊗^L K₀) ⊣ K ⊗^L L(p₁)^*(-)` (Theorem 5.18 for `(p₁, K)`, with
`K₀ = 𝐑𝓗om(K, p₁^×𝒪)`) and `K' ≅ K₀`, the adjunction
`(E ↦ R(p₁)_*(L(p₂)^*E ⊗^L K')) ⊣ (G ↦ R(p₂)_*(K ⊗^L L(p₁)^*G))`: the composite with
`L(p₂)^* ⊣ R(p₂)_*`. -/
def transformLeftAdjOfIso (hp₁qc : IsQuasiCompact B S hS p₁.hom)
    (hp₁qs : IsQuasiSeparated B S hS p₁.hom) (hp₂qc : IsQuasiCompact B S hS p₂.hom)
    (hp₂qs : IsQuasiSeparated B S hS p₂.hom) (K K₀ K' : (Dqc Z).FullSubcategory)
    (adj518 : tensorQcRight K₀ ⋙ pushQc p₁ hp₁qc hp₁qs ⊣
      pullQc p₁ ⋙ tensorQc K)
    (e : K' ≅ K₀) :
    transform p₂ p₁ hp₁qc hp₁qs K' ⊣
      pullQc p₁ ⋙ tensorQc K ⋙ pushQc p₂ hp₂qc hp₂qs :=
  ((pullQcPushQcAdj p₂ hp₂qc hp₂qs).comp adj518).ofNatIsoLeft
    (isoWhiskerLeft (pullQc p₂)
      (isoWhiskerRight (tensorQcRightMapIso e.symm) (pushQc p₁ hp₁qc hp₁qs)))

/-- **Lemma 9.5** (`lem:left_adjoint`), from Theorem 5.18: for a span `p₁ : Z ⟶ Y₁`,
`p₂ : Z ⟶ Y₂` (`Z = Y₁ ×_S Y₂`), `K ∈ D_qc(Z)` and
`K' := 𝐑𝓗om(K, p₁^×𝒪_{Y₁})`, if `adj518` is the adjunction
`R(p₁)_*(- ⊗^L K') ⊣ K ⊗^L L(p₁)^*(-)` of Theorem 5.18 (`thm:adjoint_dqc_for_f-quasi-perfect`)
for `(p₁, K)`, then `Φ_{K'} ⊣ Φ_K` on `D_qc`:
`(E ↦ R(p₁)_*(L(p₂)^*E ⊗^L K')) ⊣ (G ↦ R(p₂)_*(K ⊗^L L(p₁)^*G))`.  For `K` pseudo-coherent and
relatively perfect over `Y₁`, as printed, `adj518` holds. -/
def transformLeftAdjOfPushTensorAdj (hp₁ : IsQcqsHom p₁) (hp₂qc : IsQuasiCompact B S hS p₂.hom)
    (hp₂qs : IsQuasiSeparated B S hS p₂.hom)
    (adj518 : tensorQcRight ((qcHom adjZ K).obj
          ((Duality.upperTimes p₁ hp₁).obj (structureQcObj Y₁))) ⋙
        pushQc p₁ hp₁.qc hp₁.qs ⊣ pullQc p₁ ⋙ tensorQc K) :
    transform p₂ p₁ hp₁.qc hp₁.qs
        ((qcHom adjZ K).obj ((Duality.upperTimes p₁ hp₁).obj (structureQcObj Y₁))) ⊣
      pullQc p₁ ⋙ tensorQc K ⋙ pushQc p₂ hp₂qc hp₂qs :=
  transformLeftAdjOfIso p₁ p₂ hp₁.qc hp₁.qs hp₂qc hp₂qs K _ _ adj518
    (Iso.refl _)

/-! ### Lemma 9.5 with Theorem 5.18 -/

/-- **Lemma 9.5** (`lem:left_adjoint`), from theorems of AxiomMath: for a span `p₁ : Z ⟶ Y₁`,
`p₂ : Z ⟶ Y₂` of algebraic spaces with `p₁` as in Stacks 0E55 and `Y₁` quasi-compact
(`Z = Y₁ ×_S Y₂`), and `K ∈ D_qc(Z)` pseudo-coherent and `p₁`-quasi-perfect,
`Φ_{K'} ⊣ Φ_K` on `D_qc`, with `K' := 𝐑𝓗om(K, p₁^×𝒪_{Y₁})`:

`(E ↦ R(p₁)_*(L(p₂)^*E ⊗^L K')) ⊣ (G ↦ R(p₂)_*(K ⊗^L L(p₁)^*G))`.

`transformLeftAdjOfPushTensorAdj` with the adjunction of Theorem 5.18
(`RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor`).  GL26 writes `p₁^!` for `p₁^×`
(Lemma 2.22, `p₁` proper).

General form: the hypothesis is that `K` is `p₁`-quasi-perfect, with `p₁` as in Stacks 0E55 and `Y₁`
quasi-compact; in Setup 2.20 it holds for `K` relatively perfect over `Y₁` (Lemma 5.7,
`lem:f_perf_implies_perf_preserved`, `p₁` being proper between Noetherian spaces).  The statement as
printed is `BaseChange.exists_adjunction_leftAdjointKernel`. -/
@[paper GL26 "lem:left_adjoint" "K quasi-perfect over p₁ in place of relatively perfect"]
def transformLeftAdj (hp₁ : IsQcqsHom p₁) (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hp₂qc : IsQuasiCompact B S hS p₂.hom) (hp₂qs : IsQuasiSeparated B S hS p₂.hom)
    (hK : IsQuasiPerfect p₁ K.obj) (hKpc : AlgebraicSpace.IsPseudoCoherent Z K.obj) :
    transform p₂ p₁ hp₁.qc hp₁.qs
        ((qcHom adjZ K).obj ((Duality.upperTimes p₁ hp₁).obj (structureQcObj Y₁))) ⊣
      pullQc p₁ ⋙ tensorQc K ⋙ pushQc p₂ hp₂qc hp₂qs :=
  transformLeftAdjOfPushTensorAdj p₁ p₂ adjZ K hp₁ hp₂qc hp₂qs
    (pushTensorQcHomDualizingAdjPullTensor
      p₁ hp₁ hY₁qc adjZ K hK hKpc)

/-! ### Proposition 9.3, Lemma 9.5, Proposition 9.6 -/

section Cube

variable {Y X X' Y' W : Sp B S hS} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (sq : IsPullback g'.hom f'.hom f.hom g.hom)
  (hθ : IsIso (dqcPullPushData.theta (commSq_of_isPullback sq)))
  {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
  {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')
  (q : Y' ⟶ W) (K : (Dqc Y.obj).FullSubcategory)

/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), from Lemma 9.2 and Proposition 5.12.
For a fibered square `g' = t' : Y' ⟶ Y`, `f' = q₂ : Y' ⟶ X'`, `f = p₂ : Y ⟶ X`,
`g = t₂ : X' ⟶ X` of quasi-compact quasi-separated spaces (`Y = Y₁ ×_S Y₂`, `X = Y₂`,
`Y' = Y₁ ×_S Y₂ ×_S T`, `X' = Y₂ ×_S T`), `q = q₁ : Y' ⟶ W` (`W = Y₁ ×_S T`) and `K ∈ D_qc(Y)`,
put `K' := 𝐑𝓗om(K, f^×𝒪_X)`.  If `θ_K` is invertible (Lemma 9.2, `h92`) and the morphism of
Proposition 5.12 for `(f', L(g')^*K)` at `G = 𝒪` is invertible at every `A` (`h512`), then

`Φ_{L(t')^*K} ⊣ (A ↦ R(q₁)_*(L(t')^*K' ⊗^L L(q₂)^*A)) = Φ_{L(t')^*K'}`

on `D_qc`.  For Noetherian spaces, `f₁`, `f₂` proper flat, `t` quasi-affine and `K` pseudo-coherent
and relatively perfect over `Y₂`, as printed, `h92` and `h512` hold (module docstring). -/
def baseChangeTransformAdjOfIsIso (h92 : IsIso (relativeDualBaseChange sq hθ adjY adjY' K))
    (h512 : ∀ A : (Dqc X'.obj).FullSubcategory, IsIso (tensorComparisonQc
      f'.hom (isQcqsHom f') adjY' ((pullQc g'.hom).obj K)
      (structureQcObj X'.obj) A)) :
    transform q.hom f'.hom (isQcqsHom f').qc (isQcqsHom f').qs
        ((pullQc g'.hom).obj K) ⊣
      pullQc f'.hom ⋙ tensorQc ((pullQc g'.hom).obj
        ((qcHom adjY K).obj ((Mates.upperTimes f).obj (structureQcObj X.obj)))) ⋙
        pushQc q.hom (isQcqsHom q).qc (isQcqsHom q).qs :=
  transformAdjOfIso q.hom f'.hom
    (hp₂ := isQcqsHom f') adjY' ((pullQc g'.hom).obj K) (isQcqsHom q).qc (isQcqsHom q).qs
    h512 _ (@asIso _ _ _ _ _ h92)

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`), from Lemma 9.2 and Theorem 5.18.  For a
fibered square `g' = t' : Y' ⟶ Y`, `f' = q₁ : Y' ⟶ X'`, `f = p₁ : Y ⟶ X`, `g = t₁ : X' ⟶ X`
(`Y = Y₁ ×_S Y₂`, `X = Y₁`, `X' = Y₁ ×_S T`), `q = q₂ : Y' ⟶ W` (`W = Y₂ ×_S T`) and
`K ∈ D_qc(Y)`, put `K' := 𝐑𝓗om(K, f^×𝒪_X)`.  If `θ_K` is invertible (Lemma 9.2, `h92`) and
`adj518` is the adjunction of Theorem 5.18 for `(f', L(t')^*K)`, then
`Φ_{L(t')^*K'} ⊣ Φ_{L(t')^*K}` on `D_qc`:

`(E ↦ R(q₁)_*(L(q₂)^*E ⊗^L L(t')^*K')) ⊣ (G ↦ R(q₂)_*(L(t')^*K ⊗^L L(q₁)^*G))`. -/
def baseChangeTransformLeftAdjOfPushTensorAdj
    (h92 : IsIso (relativeDualBaseChange sq hθ adjY adjY' K))
    (adj518 : tensorQcRight ((qcHom adjY' ((pullQc g'.hom).obj K)).obj
          ((Mates.upperTimes f').obj (structureQcObj X'.obj))) ⋙
        pushQc f'.hom (isQcqsHom f').qc (isQcqsHom f').qs ⊣
      pullQc f'.hom ⋙ tensorQc ((pullQc g'.hom).obj K)) :
    transform q.hom f'.hom (isQcqsHom f').qc (isQcqsHom f').qs
        ((pullQc g'.hom).obj
          ((qcHom adjY K).obj ((Mates.upperTimes f).obj (structureQcObj X.obj)))) ⊣
      pullQc f'.hom ⋙ tensorQc ((pullQc g'.hom).obj K) ⋙
        pushQc q.hom (isQcqsHom q).qc (isQcqsHom q).qs :=
  transformLeftAdjOfIso f'.hom q.hom (isQcqsHom f').qc (isQcqsHom f').qs
    (isQcqsHom q).qc (isQcqsHom q).qs _ _ _ adj518 (@asIso _ _ _ _ _ h92)

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`), from Lemma 9.2 alone (`h92`), the adjunction
of Theorem 5.18 for `(f', L(t')^*K)` being
`RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor`: in the situation of
`baseChangeTransformLeftAdjOfPushTensorAdj`, if `θ_K` is invertible and `L(t')^*K` is
`f'`-quasi-perfect and pseudo-coherent, then `Φ_{L(t')^*K'} ⊣ Φ_{L(t')^*K}` on `D_qc`. In GL26's
setting (`t` quasi-affine, `K` pseudo-coherent and relatively perfect over `Y₁`) `L(t')^*K` is
pseudo-coherent (Stacks 08H4) and relatively perfect over `Y₁ ×_S T`
(`BaseChange.isRelPerfOverFst_baseChangeKernel`), hence `f'`-quasi-perfect (GL26 Lemma 5.7). -/
def baseChangeTransformLeftAdjOfIsIso (h92 : IsIso (relativeDualBaseChange sq hθ adjY adjY' K))
    (hK' : IsQuasiPerfect f'.hom ((pullQc g'.hom).obj K).obj)
    (hKpc' : AlgebraicSpace.IsPseudoCoherent Y'.obj ((pullQc g'.hom).obj K).obj) :
    transform q.hom f'.hom (isQcqsHom f').qc (isQcqsHom f').qs
        ((pullQc g'.hom).obj
          ((qcHom adjY K).obj ((Mates.upperTimes f).obj (structureQcObj X.obj)))) ⊣
      pullQc f'.hom ⋙ tensorQc ((pullQc g'.hom).obj K) ⋙
        pushQc q.hom (isQcqsHom q).qc (isQcqsHom q).qs :=
  baseChangeTransformLeftAdjOfPushTensorAdj sq hθ adjY adjY' q K h92
    (pushTensorQcHomDualizingAdjPullTensor
      f'.hom (isQcqsHom f') X'.property.1
      adjY' ((pullQc g'.hom).obj K) hK' hKpc')

end Cube

end DCAG.BaseChange
