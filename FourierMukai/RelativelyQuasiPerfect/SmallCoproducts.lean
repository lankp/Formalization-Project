/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.RelativelyQuasiPerfect.Preservation
public import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.NonVacuity
public import FourierMukai.CategoricalPreliminaries.StacksBridges
public import FourierMukai.CategoricalPreliminaries.CompactAdjunction

/-!
# GL26 Lemma 5.11: `f`-quasi-perfectness via small coproducts

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`):

* **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`): let `f : Y ⟶ X` be a morphism of
  quasi-compact quasi-separated algebraic spaces.  For `E ∈ D_qc(Y)`, `E` is `f`-quasi-perfect iff
  `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)` preserves small coproducts
  (`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom`).  Proved, as stated.

## Main definitions

* `FourierMukai.RelativelyQuasiPerfect.pushTensorQcHomAdj`: `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` on
  `D_qc` (GL26, proof of Lemma 5.11): the composite of `(- ⊗^L E) ⊣ 𝐑𝓗om(E, -)` on `D_qc(Y)`
  (Lemma 2.11, `tensorQcRightQcHomAdj`) and `Rf_* ⊣ f^×` (Stacks 0E55, `upperTimesAdj`).

## Main results

* `FourierMukai.RelativelyQuasiPerfect.isCompactAb_iff_perf`: Stacks 09M8, in the form used here:
  for `X` quasi-compact and quasi-separated, an object of `D_qc(X)` is compact against `Type
  u`-indexed direct sums iff it is perfect.
* `FourierMukai.RelativelyQuasiPerfect.isZeroDetecting_of_isCompactGeneratorQc`: a compact
  generator `P` of `D_qc(X)` detects zero objects of `D_qc(X)`: `K ∈ D_qc(X)` is zero if every
  morphism `P[n] ⟶ K` of `D_qc(X)` is zero.
* `FourierMukai.RelativelyQuasiPerfect.isZero_of_forall_isCompactAb_hom_eq_zero`: for `Y`
  quasi-compact and quasi-separated, an object of `D_qc(Y)` with no nonzero morphism from a
  compact object is zero: `D_qc(Y)` is compactly generated ([Stacks, Tag 09IY]).
* `isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom`:
  Lemma 5.11 (`lem:f-quasi-perfect_via_small_coproducts`): let `f : Y ⟶ X` be a morphism of
  quasi-compact quasi-separated algebraic spaces (`IsQcqsHom f`, `X` quasi-compact) and `E ∈
  D_qc(Y)`; then `E` is `f`-quasi-perfect iff `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)` preserves
  small (`Type u`-indexed) coproducts.

## Implementation notes

### Proof

There is an adjunction `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` on `D_qc` (`pushTensorQcHomAdj`, the
composite of Lemma 2.11's `(- ⊗^L E) ⊣ 𝐑𝓗om(E, -)` and of `Rf_* ⊣ f^×`, Stacks 0E55), and the claim
is Neeman 1996, Theorem 5.1
(`FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff`,
`FourierMukai/CategoricalPreliminaries/CompactAdjunction.lean`, proved there): the right adjoint
preserves coproducts iff the left adjoint preserves compact objects, `D_qc(Y)` being compactly
generated (Stacks 09IY, through `RelativelyQuasiPerfect.exists_isCompactGeneratorQc`).  The compact
objects of `D_qc` are the perfect ones (Stacks 09M8), and `Rf_*(P ⊗^L E) ≅ Rf_*(E ⊗^L P)` (symmetry
of `⊗^L`), so "the left adjoint preserves compact objects" is Definition 5.1.

### Formal statements

* "Small coproducts" are `Type u`-indexed coproducts, where `u` is the universe of the site
  (`D_qc` has these, Stacks 08F3, and no larger ones); compactness is against them
  (AxiomMath's `IsCompactObject.{u}`, the repository's `IsCompactAb.{u}`).
* `𝐑𝓗om(E, -)` on `D_qc(Y)` is `qcHom adjY E` for any coherator `adjY : i ⊣ Q` of `Y` (GL26
  Lemma 2.11); `f^×` is `Duality.upperTimes`.
* `f` satisfies the hypotheses of Stacks 0E55 (`IsQcqsHom`: `Y` quasi-compact quasi-separated, `X`
  quasi-separated, `f` quasi-compact and quasi-separated) and `X` is quasi-compact, as in
  `isQuasiPerfect_sheafHomObj_upperTimes_of_perf`.

The proofs use AxiomMath's `AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`,
`AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`,
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`,
`AlgebraicGeometry.Space.exists_isPerfect_generator_of_supported`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`,
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`. Neeman's theorem is proved in
`FourierMukai/CategoricalPreliminaries/CompactAdjunction.lean`, not assumed.

## References

* [GL26] Lemmas 2.11 and 5.11.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07LS, 08F3, 09IY, 09M8, 0E55.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space Opposite FourierMukai.WeakApproximability

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace FourierMukai.RelativelyPerfect

open FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The adjunction `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` -/

/-- **`Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` on `D_qc`** (GL26, proof of Lemma 5.11): the composite of
`(- ⊗^L E) ⊣ 𝐑𝓗om(E, -)` on `D_qc(Y)` (Lemma 2.11, `tensorQcRightQcHomAdj`) and
`Rf_* ⊣ f^×` (Stacks 0E55, `upperTimesAdj`). -/
def pushTensorQcHomAdj {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) :
    tensorQcRight E ⋙ pushQc f hf.qc hf.qs ⊣
      upperTimes f hf ⋙ qcHom adjY E :=
  (tensorQcRightQcHomAdj adjY E).comp (upperTimesAdj f hf)

/-! ### Compact objects of `D_qc` -/

/-- **Stacks 09M8**, in the form used here: for `X` quasi-compact and quasi-separated, an object
of `D_qc(X)` is compact against `Type u`-indexed direct sums iff it is perfect.  AxiomMath's
compactness `IsCompactObject.{u}` is `IsCompactAb.{u}` (Stacks 07LS,
`CategoricalPreliminaries.isCompactObject_iff_isCompactAb`). -/
theorem isCompactAb_iff_perf {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (P : (Dqc X).FullSubcategory) :
    IsCompactAb.{u} P ↔ Perf X P.obj :=
  (CategoricalPreliminaries.isCompactObject_iff_isCompactAb P).symm.trans
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs P)

/-- A compact generator `P` of `D_qc(X)` detects zero objects of `D_qc(X)`: `K ∈ D_qc(X)` is zero
if every morphism `P[n] ⟶ K` of `D_qc(X)` is zero. -/
theorem isZeroDetecting_of_isCompactGeneratorQc {X : AlgebraicSpaces B S hS}
    {P : (Dqc X).FullSubcategory} (hP : IsCompactGeneratorQc P) : IsZeroDetecting P := by
  refine isZeroDetecting_iff.2 fun {K} hK ↦ ?_
  refine IsZero.of_full_of_faithful_of_isZero (Dqc X).ι K (hP.isZero K.obj K.property fun n g ↦ ?_)
  have h := congrArg (fun φ ↦ φ.hom)
    (hK n (ObjectProperty.homMk (((Dqc X).ι.commShiftIso n).hom.app P ≫ g)))
  change ((Dqc X).ι.commShiftIso n).hom.app P ≫ g = 0 at h
  calc g = ((Dqc X).ι.commShiftIso n).inv.app P ≫
        (((Dqc X).ι.commShiftIso n).hom.app P ≫ g) := by
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    _ = 0 := by rw [h, comp_zero]

/-- For `Y` quasi-compact and quasi-separated, an object of `D_qc(Y)` with no nonzero morphism from
a compact object is zero: `D_qc(Y)` is compactly generated ([Stacks, Tag 09IY]). -/
theorem isZero_of_forall_isCompactAb_hom_eq_zero {Y : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    {M : (Dqc Y).FullSubcategory}
    (hM : ∀ A : (Dqc Y).FullSubcategory, IsCompactAb.{u} A → ∀ g : A ⟶ M, g = 0) : IsZero M := by
  obtain ⟨G, hG⟩ := exists_isCompactGeneratorQc Y hYqc hYqs
  exact isZeroDetecting_iff.1 (isZeroDetecting_of_isCompactGeneratorQc hG) fun n g ↦
    hM _ (isCompactAb_shift _ n
    ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb (C := (Dqc Y).FullSubcategory) G).1
      hG.isCompactObject)) g

/-! ### Lemma 5.11 -/

/-- **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces (`IsQcqsHom f`, `X` quasi-compact) and
`E ∈ D_qc(Y)`.  Then `E` is `f`-quasi-perfect
iff `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)` preserves small (`Type u`-indexed) coproducts.  Here
`𝐑𝓗om(E, -) = qcHom adjY E` for any coherator `adjY` of `Y` (Lemma 2.11).

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. For any $E\in D_{\operatorname{qc}}(Y)$, $E$ is $f$-quasi-perfect if, and only if,
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,f^\times (-))\colon D_{\operatorname{qc}}(X)
\to D_{\operatorname{qc}}(Y)$ preserves small coproducts. -/
@[paper GL26 "lem:f-quasi-perfect_via_small_coproducts"]
theorem isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hXqc : IsQuasiCompactSpace B S hS X.1) :
    IsQuasiPerfect f E.obj ↔ ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (upperTimes f hf ⋙ qcHom adjY E) := by
  have : HasCoproducts.{u} (Dqc Y).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) Y.1 Y.2
  have : HasCoproducts.{u} (Dqc X).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) X.1 X.2
  let adj := pushTensorQcHomAdj f hf adjY E
  refine Iff.trans ?_
    (FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff.{u} adj
      fun _ ↦ isZero_of_forall_isCompactAb_hom_eq_zero hf.srcQc hf.srcQs).symm
  constructor
  · intro hE A hA
    rw [isCompactAb_iff_perf hf.srcQc hf.srcQs] at hA
    rw [isCompactAb_iff_perf hXqc hf.tgtQs]
    exact RingedSite.IsPerfect.of_iso _ (hE.perf_push_tensorObj hA)
      ((push f).mapIso (((tensorBraiding Y).app E.obj).app A.obj))
  · intro hF
    refine isQuasiPerfect_iff.2 ⟨E.property, fun P hP ↦ ?_⟩
    let P' : (Dqc Y).FullSubcategory := ⟨P,
      AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB Y P hP⟩
    have h := (isCompactAb_iff_perf hXqc hf.tgtQs _).1
      (hF P' ((isCompactAb_iff_perf hf.srcQc hf.srcQs P').2 hP))
    exact RingedSite.IsPerfect.of_iso _ h
      ((push f).mapIso (((tensorBraiding Y).app E.obj).app P).symm)

end FourierMukai.RelativelyQuasiPerfect
