/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.RelativelyQuasiPerfect.Preservation
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.NonVacuity
import FourierMukai.CategoricalPreliminaries.StacksBridges
import FourierMukai.CategoricalPreliminaries.CompactAdjunction

/-!
# GL26 Lemma 5.11: `f`-quasi-perfectness via small coproducts

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`):

* **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`): let `f : Y ⟶ X` be a morphism of
  quasi-compact quasi-separated algebraic spaces.  For `E ∈ D_qc(Y)`, `E` is `f`-quasi-perfect iff
  `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)` preserves small coproducts
  (`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom`).  Proved, as stated.

## Proof

There is an adjunction `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` on `D_qc` (`pushTensorQcHomAdj`, the
composite of Lemma 2.11's `(- ⊗^L E) ⊣ 𝐑𝓗om(E, -)` and of `Rf_* ⊣ f^×`, Stacks 0E55), and the claim
is Neeman 1996, Theorem 5.1
(`FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff`,
`FourierMukai/CategoricalPreliminaries/CompactAdjunction.lean`, proved there): the right adjoint
preserves coproducts iff the left adjoint preserves compact objects, `D_qc(Y)` being compactly
generated (Stacks 09IY, through `RelativelyQuasiPerfect.exists_isCompactGeneratorQc`).  The compact
objects of `D_qc` are the perfect ones (Stacks 09M8), and `Rf_*(P ⊗^L E) ≅ Rf_*(E ⊗^L P)` (symmetry
of `⊗^L`), so "the left adjoint preserves compact objects" is Definition 5.1.

## Rendering

* "Small coproducts" are `Type u`-indexed coproducts, where `u` is the universe of the site
  (`D_qc` has these, Stacks 08F3, and no larger ones); compactness is against them
  (AxiomMath's `IsCompactObject.{u}`, the repository's `IsCompactAb.{u}`).
* `𝐑𝓗om(E, -)` on `D_qc(Y)` is `qcHom adjY E` for any coherator `adjY : i ⊣ Q` of `Y` (GL26
  Lemma 2.11); `f^×` is `Duality.upperTimes`.
* `f` satisfies the hypotheses of Stacks 0E55 (`IsQcqsHom`: `Y` quasi-compact quasi-separated, `X`
  quasi-separated, `f` quasi-compact and quasi-separated) and `X` is quasi-compact, as in
  `isQuasiPerfect_sheafHomObj_upperTimes_of_perf`.

## Implementation notes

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
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space Opposite FourierMukai.WeakApproximability

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace FourierMukai.RelativelyPerfect

open FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### The adjunction `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` -/

variable {hZ} in
/-- **`Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` on `D_qc`** (GL26, proof of Lemma 5.11): the composite of
`(- ⊗^L E) ⊣ 𝐑𝓗om(E, -)` on `D_qc(Y)` (Lemma 2.11, `tensorQcRightQcHomAdj`) and
`Rf_* ⊣ f^×` (Stacks 0E55, `upperTimesAdj`). -/
def pushTensorQcHomAdj {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) :
    tensorQcRight E ⋙ pushQc f hf.qc hf.qs ⊣
      upperTimes f hf ⋙ qcHom adjY E :=
  (tensorQcRightQcHomAdj adjY E).comp (upperTimesAdj f hf)

/-! ### Compact objects of `D_qc` -/

variable {hZ} in
/-- **Stacks 09M8**, in the form used here: for `X` quasi-compact and quasi-separated, an object
of `D_qc(X)` is compact against `Type u`-indexed direct sums iff it is perfect.  AxiomMath's
compactness `IsCompactObject.{u}` is `IsCompactAb.{u}` (Stacks 07LS,
`CategoricalPreliminaries.isCompactObject_iff_isCompactAb`). -/
theorem isCompactAb_iff_perf {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (P : (Dqc X).FullSubcategory) :
    IsCompactAb.{u} P ↔ Perf X P.obj :=
  (CategoricalPreliminaries.isCompactObject_iff_isCompactAb P).symm.trans
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs P)

/-! ### Lemma 5.11 -/

variable {hZ} in
/-- **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces (`IsQcqsHom hZ f`, `X` quasi-compact) and
`E ∈ D_qc(Y)`.  Then `E` is `f`-quasi-perfect
iff `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)` preserves small (`Type u`-indexed) coproducts.  Here
`𝐑𝓗om(E, -) = qcHom adjY E` for any coherator `adjY` of `Y` (Lemma 2.11).

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. For any $E\in D_{\operatorname{qc}}(Y)$, $E$ is $f$-quasi-perfect if, and only if,
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,f^\times (-))\colon D_{\operatorname{qc}}(X)
\to D_{\operatorname{qc}}(Y)$ preserves small coproducts. -/
@[paper GL26 "lem:f-quasi-perfect_via_small_coproducts"]
theorem isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hXqc : IsQuasiCompactSpace B S hS X.1) :
    IsQuasiPerfect f E.obj ↔ ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (upperTimes f hf ⋙ qcHom adjY E) := by
  have : HasCoproducts.{u} (Dqc Y).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) Y.1 Y.2
  have : HasCoproducts.{u} (Dqc X).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) X.1 X.2
  let adj := pushTensorQcHomAdj f hf adjY E
  -- `D_qc(Y)` is compactly generated (Stacks 09IY).
  obtain ⟨G, hG⟩ := exists_isCompactGeneratorQc Y hf.srcQc hZ
    hf.srcQs
  let G' : (Dqc Y).FullSubcategory := G
  have hGc : ∀ n : ℤ, IsCompactAb.{u} (G'⟦n⟧) := fun n =>
    isCompactAb_shift _ n ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb G').1 hG.1)
  have hgen : ∀ M : (Dqc Y).FullSubcategory,
      (∀ A : (Dqc Y).FullSubcategory, IsCompactAb.{u} A → ∀ g : A ⟶ M, g = 0) →
        IsZero M := by
    intro M hM
    refine IsZero.of_full_of_faithful_of_isZero (Dqc Y).ι M (hG.2 M.obj M.property fun n g => ?_)
    have h := congrArg (fun φ => φ.hom)
      (hM _ (hGc n) (ObjectProperty.homMk (((Dqc Y).ι.commShiftIso n).hom.app G' ≫ g)))
    change ((Dqc Y).ι.commShiftIso n).hom.app G' ≫ g = 0 at h
    calc g = ((Dqc Y).ι.commShiftIso n).inv.app G' ≫
          (((Dqc Y).ι.commShiftIso n).hom.app G' ≫ g) := by
          rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      _ = 0 := by rw [h, comp_zero]
  refine Iff.trans ?_
    (FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff.{u} adj
      hgen).symm
  constructor
  · intro hE A hA
    rw [isCompactAb_iff_perf hf.srcQc hf.srcQs] at hA
    rw [isCompactAb_iff_perf hXqc hf.tgtQs]
    exact RingedSite.IsPerfect.of_iso _ (hE.2 A.obj hA)
      ((push f).mapIso (((tensorBraiding Y).app E.obj).app A.obj))
  · intro hF
    refine ⟨E.property, fun P hP => ?_⟩
    let P' : (Dqc Y).FullSubcategory := ⟨P,
      AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB Y P hP⟩
    have h := (isCompactAb_iff_perf hXqc hf.tgtQs _).1
      (hF P' ((isCompactAb_iff_perf hf.srcQc hf.srcQs P').2 hP))
    exact RingedSite.IsPerfect.of_iso _ h
      ((push f).mapIso (((tensorBraiding Y).app E.obj).app P).symm)

end FourierMukai.RelativelyQuasiPerfect
