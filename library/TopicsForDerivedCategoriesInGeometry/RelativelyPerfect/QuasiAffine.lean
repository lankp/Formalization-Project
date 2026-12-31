/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentDerivedPushforwardAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageSpecFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineCanonicalFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.QuasiAffine
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded

/-!
# The direct image along a quasi-affine morphism reflects boundedness

For a quasi-affine morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces and
`E ∈ D_qc(Y)`, `Rf_*E ∈ D^b_qc(X)` implies `E ∈ D^b_qc(Y)` ([GL26, Lemma 4.4]).

## Main results

"`Rf_*` reflects boundedness on `D_qc(Y)`" is `PushReflectsBounded f`.

* `pushReflectsBounded_of_isAffineHom`: for `p` affine (`Rp_*` is `t`-exact and
  conservative on `D_qc`).
* `pushReflectsBounded_of_isOpenImmersion`: for `j` an open immersion (`Lj^* Rj_* ≅ id`, `j` flat).
* `pushReflectsBounded_comp_of_factorization`: for a morphism given with a factorization
  `f = j ≫ p`, `j` a quasi-compact open immersion and `p` affine.
* `pushReflectsBounded_of_isQuasiAffineHom`: for a quasi-affine morphism.

## Implementation notes

A quasi-compact quasi-separated quasi-affine morphism is a quasi-compact open immersion followed by
an affine morphism, through the relative spectrum of the direct image of the structure sheaf
(`directImageSpec`, `isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec`).

### Formal statements

`pushReflectsBounded_comp_of_factorization` needs no quasi-compactness or quasi-separatedness of
`Y`, `X`.

## References

* [GL26] Lemma 4.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 073H, 081X, 086S.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] modulePushforward_additive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Rf_*` reflects boundedness on `D_qc`**: every `E ∈ D_qc(Y)` with `Rf_*E ∈ D^b_qc(X)` lies
in `D^b_qc(Y)` (the conclusion of GL26 Lemma 4.4, `lem:quasi_affine_reflects_boundedness`). -/
def PushReflectsBounded {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) : Prop :=
  ∀ E : D B S hS Y, Dqc Y E → Dbqc X ((push f).obj E) → Dbqc Y E

/-- `Rf_*` reflects boundedness on `D_qc` if and only if every `E ∈ D_qc(Y)` with
`Rf_*E ∈ D^b_qc(X)` lies in `D^b_qc(Y)`. -/
theorem pushReflectsBounded_iff {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} :
    PushReflectsBounded f ↔
      ∀ E : D B S hS Y, Dqc Y E → Dbqc X ((push f).obj E) → Dbqc Y E :=
  Iff.rfl

/-! ### Affine morphisms -/

/-- **`Rp_*` reflects boundedness on `D_qc` for `p` affine** (GL26, proof of Lemma 4.4: "`Rf'_*` is
conservative and `t`-exact", Stacks 0E4R and 073H). -/
theorem pushReflectsBounded_of_isAffineHom
    {P X : AlgebraicSpaces B S hS} (p : P ⟶ X) (hp : IsAffineHom B S hS p.hom) :
    PushReflectsBounded p := by
  intro E hE h
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (Perfectness.dbqc_iff _).1 h
  have : (Dqc P).IsClosedUnderIsomorphisms := AlgebraicSpace.instIsClosedUnderIsomorphismsDqc P
  have htr' : ∀ (K : D B S hS P) (n : ℤ), Dqc P K →
      Dqc P ((DerivedCategory.TStructure.t.truncLE n).obj K) ∧
        Dqc P ((DerivedCategory.TStructure.t.truncGT n).obj K) := fun K n hK ↦
    have h₁ := AlgebraicGeometry.Space.qcohDerived_truncLE (X := P.1) (hX := P.2) K n hK
    ⟨h₁, (Dqc P).ext_of_isTriangulatedClosed₃
      ((DerivedCategory.TStructure.t.triangleLEGT n).obj K)
      (DerivedCategory.TStructure.t.triangleLEGT_distinguished n K) h₁ hK⟩
  have hle' : ∀ (K : D B S hS P) (n : ℤ), Dqc P K → K.IsLE n → ((push p).obj K).IsLE n :=
    fun K n hK hn ↦ Perfectness.isLE_push_of_isAffineHom p hp hK n hn
  have hge' : ∀ (K : D B S hS P) (n : ℤ), Dqc P K → K.IsGE n → ((push p).obj K).IsGE n :=
    fun K n _ hn ↦ Perfectness.isGE_push p K n hn
  have hzero : ∀ K : D B S hS P, Dqc P K → IsZero ((push p).obj K) → IsZero K :=
    fun K hK hz ↦ AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom
      B S hS p hp K hK hz
  exact (Perfectness.dbqc_iff _).2 ⟨⟨a, b,
    isGE_of_isGE_obj DerivedCategory.TStructure.t DerivedCategory.TStructure.t (push p) (Dqc P)
      htr' hle' hge' hzero E hE a ha,
    isLE_of_isLE_obj DerivedCategory.TStructure.t DerivedCategory.TStructure.t (push p) (Dqc P)
      htr' hle' hge' hzero E hE b hb⟩, hE⟩

/-! ### Open immersions -/

/-- **`Rj_*` reflects boundedness for `j` an open immersion**: `E ≅ Lj^* Rj_* E`
(`AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`) and `Lj^*` preserves
`D^b_qc` (`j` is étale).  For every `E ∈ D(𝒪_Y)`. -/
theorem pushReflectsBounded_of_isOpenImmersion {Y P : AlgebraicSpaces B S hS} (j : Y ⟶ P)
    (hj : IsOpenImmersion B S hS j.hom) : PushReflectsBounded j := by
  intro E _ h
  have hét := isEtale_of_isOpenImmersion B S hS hj
  have := WeakApproximability.mono_of_isOpenImmersion j hj
  have : IsIso ((pullPushAdj j).counit.app E) :=
    WeakApproximability.isIso_pullPushAdj_counit_app j hét E
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _
        ((AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono B S hS) j hét)
        E)
  refine Perfectness.dbqc_of_iso (asIso ((pullPushAdj j).counit.app E)) ?_
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩ := h
  exact ⟨⟨⟨a, fun i hi ↦ WeakApproximability.isZero_homology_pull_of_isEtale j hét _ i (ha i hi)⟩,
    ⟨b, fun i hi ↦ WeakApproximability.isZero_homology_pull_of_isEtale j hét _ i (hb i hi)⟩⟩,
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS j _ hq⟩

/-! ### Quasi-affine morphisms reflect boundedness -/

/-- **Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`), **for a morphism given with its
factorization** `f = j ≫ p` through a quasi-compact open immersion `j : Y ⟶ P` and an affine
morphism `p : P ⟶ X`: for `E ∈ D_qc(Y)`, `R(j ≫ p)_*E ∈ D^b_qc(X)` implies `E ∈ D^b_qc(Y)`.  By
Stacks 081X every quasi-affine morphism of qcqs spaces has such a factorization, which gives GL26's
Lemma 4.4 (`pushReflectsBounded_of_isQuasiAffineHom`). -/
theorem pushReflectsBounded_comp_of_factorization {Y P X : AlgebraicSpaces B S hS}
    (j : Y ⟶ P) (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom) :
    PushReflectsBounded (j ≫ p) := by
  intro E hE h
  have hqc : Dqc P ((push j).obj E) :=
    AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS j hjqc
      (WeakApproximability.isQuasiSeparated_of_isOpenImmersion j hj) E hE
  have h₁ : Dbqc X ((push p).obj ((push j).obj E)) :=
    Perfectness.dbqc_of_iso ((smallEtaleDerivedPushforwardCompIso B S hS j p).app E).symm h
  exact pushReflectsBounded_of_isOpenImmersion j hj E hE
    (pushReflectsBounded_of_isAffineHom p hp _ hqc h₁)

/-- **Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`): for a quasi-affine
morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces, `Rf_*` reflects boundedness
on `D_qc(Y)`.  Such an `f` is a quasi-compact open immersion followed by an affine morphism.

Source statement: Let $f\colon Y \to X$ be a quasi-affine morphism of quasi-compact quasi-separated
algebraic spaces. If $E\in D_{\operatorname{qc}}(Y)$ satisfies $\mathbf{R}f_\ast E \in
D^b_{\operatorname{qc}}(X)$, then $E\in D^b_{\operatorname{qc}}(Y)$. -/
@[paper GL26 "lem:quasi_affine_reflects_boundedness"]
theorem pushReflectsBounded_of_isQuasiAffineHom
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : Duality.IsQcqsHom f)
    (_hXqc : IsQuasiCompactSpace B S hS X.1) (hfqa : AlgebraicSpace.IsQuasiAffineHom f) :
    PushReflectsBounded f := by
  have hfqc : IsQuasiCompact B S hS f.hom := hf.qc
  have hfqs : IsQuasiSeparated B S hS f.hom := hf.qs
  let P := directImageSpec B S hS f hfqc hfqs
  let j : Y ⟶ P.obj.left := (toDirectImageSpec B S hS f hfqc hfqs).left
  have hw : j ≫ P.obj.hom = f := Over.w (toDirectImageSpec B S hS f hfqc hfqs)
  have hp : IsAffineHom B S hS P.obj.hom.hom := P.property
  have hj : IsOpenImmersion B S hS j.hom :=
    (isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec B S hS f hfqc hfqs).1 hfqa
  have hpqs : IsQuasiSeparated B S hS P.obj.hom.hom :=
    isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isAffineHom B S hS P.obj.hom.hom P.obj.left.2 X.2 hp)
  have hcomp : IsQuasiCompact B S hS (j.hom ≫ P.obj.hom.hom) := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, hw]
    exact hfqc
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_comp_of_isQuasiSeparated B S hS j.hom P.obj.hom.hom Y.2 X.2 hcomp hpqs
  have h := pushReflectsBounded_comp_of_factorization
    j P.obj.hom hj hjqc hp
  rw [hw] at h
  exact h

end DCAG.RelativelyPerfect
