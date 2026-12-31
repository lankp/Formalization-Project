/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineComposition
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.OpenPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Recollement
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Affine
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Basic
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorPerfect

/-!
# GL26 §4: boundedness in `D_qc`, Lemma 4.3 and Remark 4.2 (1), over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §4
(`sec:relative_perfect`).

* `D^b_qc` consists of the objects of `D_qc` in `D^{≥ a} ∩ D^{≤ b}` for some `a`, `b`
  (`Perfectness.dbqc_iff`) and is invariant under isomorphism (`Perfectness.dbqc_of_iso`).
* Flat pullback preserves `D^b_qc` (`dbqc_pull_of_isFlat`), and faithfully flat pullback reflects it
  on `D_qc` (`dbqc_of_dbqc_pull`, GL26 Lemma 2.15).
* `⊗^L` and `Lf^*` are compatible with a commutative square (`pullTensorSquareIso`).
* `isLE_of_isLE_obj` and `isGE_of_isGE_obj` are a criterion for a triangulated functor to reflect
  the `t`-structure.

## Main results

* `DCAG.RelativelyPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated`: Lemma 4.3
  (`lem:finite_coh_dim_implies_restriction_to_bounded`): `Rf_* D^b_qc(Y) ⊆ D^b_qc(X)` for
  `f : Y ⟶ X` quasi-compact and quasi-separated with `X` quasi-compact. `dbqc_push_of_isQcqsHom` is
  the case of quasi-compact quasi-separated algebraic spaces.
* `DCAG.RelativelyPerfect.dbqc_of_isRelativelyPerfect`: Remark 4.2 (1)
  (`rmk:relative_perfects1`): an `f`-perfect object of `D_qc(Y)` lies in `D^b_qc(Y)` (take `A =
  𝒪_X`: `E ⊗^L Lf^*𝒪_X ≅ E ⊗^L 𝒪_Y ≅ E`).
* `DCAG.RelativelyPerfect.isQuasiPerfectHom_iff_isQuasiPerfect_structureDerived`: Remark
  5.2 (`rmk:quasi-perfect_morphisms`): a morphism `f : Y ⟶ X` is quasi-perfect (`Rf_*` sends
  perfect complexes to perfect complexes) iff `𝒪_Y` is `f`-quasi-perfect (Definition 5.1), since
  `𝒪_Y ⊗^L P ≅ P` (`RelativelyQuasiPerfect.leftUnitIso`).

## Implementation notes

The proofs use AxiomMath's `AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj` (Lemma 4.3);
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`,
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`,
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero` (flat pullback);
`AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule` (Remark 4.2 (1)).

## References

* [GL26] Lemmas 2.15 and 4.3, Remarks 4.2 and 5.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 08F4, 08FA, 0D6D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

/-! ### A triangulated functor that reflects the `t`-structure -/

section TReflect

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (t₁ : TStructure C) (t₂ : TStructure D)
  (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] (P : ObjectProperty C)

include t₁ t₂ in
/-- Let `G` be a triangulated functor between pretriangulated categories with `t`-structures and
`P` a property of objects stable under the truncations, such that on `P` the functor `G` preserves
`D^{≤ n}` and `D^{≥ n}` and reflects zero objects.  Then `G` reflects `D^{≤ n}` on `P`:
`G(τ_{> n} X)` is in `D^{≥ n + 1}`, and in `D^{≤ n}` as the third vertex of the image of the
truncation triangle, hence zero. -/
theorem isLE_of_isLE_obj
    (htr : ∀ (X : C) (n : ℤ), P X → P ((t₁.truncLE n).obj X) ∧ P ((t₁.truncGT n).obj X))
    (hle : ∀ (X : C) (n : ℤ), P X → t₁.IsLE X n → t₂.IsLE (G.obj X) n)
    (hge : ∀ (X : C) (n : ℤ), P X → t₁.IsGE X n → t₂.IsGE (G.obj X) n)
    (hzero : ∀ X : C, P X → IsZero (G.obj X) → IsZero X)
    (X : C) (hX : P X) (n : ℤ) (h : t₂.IsLE (G.obj X) n) : t₁.IsLE X n := by
  rw [t₁.isLE_iff_isZero_truncGT_obj]
  refine hzero _ (htr X n hX).2 ?_
  have h₁ : t₂.IsGE (G.obj ((t₁.truncGT n).obj X)) (n + 1) :=
    hge _ _ (htr X n hX).2 inferInstance
  have h₂ : t₂.IsLE (G.obj ((t₁.truncLE n).obj X)) n := hle _ _ (htr X n hX).1 inferInstance
  have hT := rot_of_distTriang _ (G.map_distinguished _ (t₁.triangleLEGT_distinguished n X))
  have h₃ : t₂.IsLE ((G.obj ((t₁.truncLE n).obj X))⟦(1 : ℤ)⟧) n :=
    have := t₂.isLE_shift (G.obj ((t₁.truncLE n).obj X)) n 1 (n - 1)
    t₂.isLE_of_le _ (n - 1) n
  have h₄ : t₂.IsLE (G.obj ((t₁.truncGT n).obj X)) n := t₂.isLE₂ _ hT n h h₃
  exact t₂.isZero _ n (n + 1)

include t₁ t₂ in
/-- In the situation of `isLE_of_isLE_obj`, `G` reflects `D^{≥ n}` on `P`. -/
theorem isGE_of_isGE_obj
    (htr : ∀ (X : C) (n : ℤ), P X → P ((t₁.truncLE n).obj X) ∧ P ((t₁.truncGT n).obj X))
    (hle : ∀ (X : C) (n : ℤ), P X → t₁.IsLE X n → t₂.IsLE (G.obj X) n)
    (hge : ∀ (X : C) (n : ℤ), P X → t₁.IsGE X n → t₂.IsGE (G.obj X) n)
    (hzero : ∀ X : C, P X → IsZero (G.obj X) → IsZero X)
    (X : C) (hX : P X) (n : ℤ) (h : t₂.IsGE (G.obj X) n) : t₁.IsGE X n := by
  rw [t₁.isGE_iff_isZero_truncLE_obj (n - 1) n (by lia)]
  refine hzero _ (htr X (n - 1) hX).1 ?_
  have h₁ : t₂.IsGE (G.obj ((t₁.truncGT (n - 1)).obj X)) n :=
    hge _ _ (htr X (n - 1) hX).2 inferInstance
  have h₂ : t₂.IsLE (G.obj ((t₁.truncLE (n - 1)).obj X)) (n - 1) :=
    hle _ _ (htr X (n - 1) hX).1 inferInstance
  have hT := inv_rot_of_distTriang _
    (G.map_distinguished _ (t₁.triangleLEGT_distinguished (n - 1) X))
  have h₃ : t₂.IsGE ((G.obj ((t₁.truncGT (n - 1)).obj X))⟦(-1 : ℤ)⟧) n :=
    have := t₂.isGE_shift (G.obj ((t₁.truncGT (n - 1)).obj X)) n (-1) (n + 1)
    t₂.isGE_of_ge _ n (n + 1)
  have h₄ : t₂.IsGE (G.obj ((t₁.truncLE (n - 1)).obj X)) n := t₂.isGE₂ _ hT n h₃ h
  exact t₂.isZero _ (n - 1) n

end TReflect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D^b_qc` -/

/- `D^b_qc(X)` as "`D_qc(X)`, in `D^{≥ a} ∩ D^{≤ b}` for some `a`, `b`", its invariance under
isomorphism and `𝒪_X[0] ∈ D^b_qc(X)` are `Perfectness.dbqc_iff`, `Perfectness.dbqc_of_iso`,
`Perfectness.dbqc_structureDerived`
(`library/TopicsForDerivedCategoriesInGeometry/Perfectness/Affine.lean`). -/

/-! ### Lemma 4.3 -/

/-- For `f : Y ⟶ X` quasi-compact and quasi-separated with `X` quasi-compact and a quasi-coherent
`𝒪_Y`-module `M`, `Rf_*M ∈ D^b_qc(X)`: there is `N` with `R^if_*M = 0` for all quasi-coherent `M`
and all `i > N` (Stacks 08FA). -/
theorem dbqc_push_singleFunctor_obj {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {M : Space.Modules.{u, u} B S hS Y.1 Y.2}
    (hM : qcoh Y M) : Dbqc X ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  obtain ⟨N, hN⟩ := AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj f hfqc hfqs
    hXqc
  have hq : Dqc Y ((DerivedCategory.singleFunctor _ 0).obj M) :=
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _ (isWeakSerre_isQuasicoherentOnSite Y) 0 hM
  exact (Perfectness.dbqc_iff _).2 ⟨⟨0, 0 + N,
      Perfectness.isGE_push f _ 0 (DerivedCategory.instIsGEObjSingleFunctor _ _),
      hN _ hq 0 (DerivedCategory.instIsLEObjSingleFunctor _ _)⟩,
    AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs _ hq⟩

/-- **Lemma 4.3** (`lem:finite_coh_dim_implies_restriction_to_bounded`):
`Rf_* D^b_qc(Y) ⊆ D^b_qc(X)` for `f : Y ⟶ X` quasi-compact and quasi-separated with `X`
quasi-compact.

By the truncation triangles, an object of `D^b_qc(Y)` is finitely built by its cohomology sheaves
(AxiomMath's `CategoryTheory.ObjectProperty.prop_of_isGE_of_isLE`), which are quasi-coherent, and
the claim holds for quasi-coherent modules (`dbqc_push_singleFunctor_obj`, Stacks 08FA).

Source statement: Let $f\colon Y \to X$ be a quasi-compact quasi-separated morphism of algebraic
spaces with $X$ quasi-compact. Then $\mathbf{R}f_\ast D^b_{\operatorname{qc}}(Y)\subseteq
D^b_{\operatorname{qc}}(X)$. -/
@[paper GL26 "lem:finite_coh_dim_implies_restriction_to_bounded"]
theorem dbqc_push_of_isQuasiCompact_of_isQuasiSeparated {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : Dbqc Y E) :
    Dbqc X ((push f).obj E) := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (Perfectness.dbqc_iff E).1 hE
  have : (Dbqc X).IsTriangulated :=
    DerivedCategoryB.derivedCategoryBBounded_isTriangulated _ (isWeakSerre_isQuasicoherentOnSite X)
  have : (Dbqc X).IsClosedUnderIsomorphisms := ⟨Perfectness.dbqc_of_iso⟩
  exact ((Dbqc X).inverseImage (push f)).prop_of_isGE_of_isLE a (b - a).toNat E ha
    (DerivedCategory.TStructure.t.isLE_of_le E b _ (by lia))
    fun q _ _ ↦ dbqc_push_singleFunctor_obj f hfqc hfqs hXqc (hq q)

/-- **Lemma 4.3** (`lem:finite_coh_dim_implies_restriction_to_bounded`), the special case of a
morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces
(`Duality.IsQcqsHom f` and `X` quasi-compact): `Rf_* D^b_qc(Y) ⊆ D^b_qc(X)`. -/
theorem dbqc_push_of_isQcqsHom
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : Duality.IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y}
    (hE : Dbqc Y E) : Dbqc X ((push f).obj E) :=
  dbqc_push_of_isQuasiCompact_of_isQuasiSeparated f hf.qc hf.qs hXqc hE

/-! ### Flat pullback and boundedness -/

section Flat

/-- **Faithfully flat pullback reflects boundedness on `D_qc`** (GL26 Lemma 2.15,
`lem:zero_object_via_covers`, last clause): for `f : Y ⟶ X` flat and surjective and
`E ∈ D_qc(X)`, `Lf^*E ∈ D^b_qc(Y)` implies `E ∈ D^b_qc(X)`. -/
theorem dbqc_of_dbqc_pull {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) {E : D B S hS X} (hE : Dqc X E)
    (h : Dbqc Y ((pull f).obj E)) : Dbqc X E := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := h
  exact ⟨⟨⟨a, fun i hi ↦
      AlgebraicSpace.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective
          f hf hs E i (hE i) (ha i hi)⟩,
    ⟨b, fun i hi ↦
      AlgebraicSpace.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective
          f hf hs E i (hE i) (hb i hi)⟩⟩, hE⟩

end Flat

/-! ### `⊗^L`, `Lf^*` and a commutative square -/

/-- For a commutative square `q ≫ f = g ≫ p`, `Lq^* Lf^* A ≅ Lg^* Lp^* A` (Stacks 0D6D,
`BaseChange.pullComp`). -/
def pullSquareIso {V U Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} {p : U ⟶ X} {q : V ⟶ Y}
    {g : V ⟶ U} (w : q ≫ f = g ≫ p) (A : D B S hS X) :
    (pull q).obj ((pull f).obj A) ≅ (pull g).obj ((pull p).obj A) :=
  ((BaseChange.pullComp B S hS q f).app A).symm ≪≫ eqToIso (by rw [w]) ≪≫
    (BaseChange.pullComp B S hS g p).app A

/-- `pullSquareIso` is the composite of the comparisons for `q ≫ f` and `g ≫ p`. -/
theorem pullSquareIso_eq {V U Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} {p : U ⟶ X} {q : V ⟶ Y}
    {g : V ⟶ U} (w : q ≫ f = g ≫ p) (A : D B S hS X) :
    pullSquareIso w A = ((BaseChange.pullComp B S hS q f).app A).symm ≪≫ eqToIso (by rw [w]) ≪≫
      (BaseChange.pullComp B S hS g p).app A :=
  rfl

/-- For a commutative square `q ≫ f = g ≫ p` of algebraic spaces,
`Lq^*(E ⊗^L Lf^*A) ≅ Lq^*E ⊗^L Lg^*(Lp^*A)`. -/
def pullTensorSquareIso {V U Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} {p : U ⟶ X}
    {q : V ⟶ Y} {g : V ⟶ U} (w : q ≫ f = g ≫ p) (E : D B S hS Y) (A : D B S hS X) :
    (pull q).obj (tensorObj E ((pull f).obj A)) ≅
      tensorObj ((pull q).obj E) ((pull g).obj ((pull p).obj A)) :=
  pullTensorIso q E ((pull f).obj A) ≪≫
    ((tensor V).obj ((pull q).obj E)).mapIso (pullSquareIso w A)

/-! ### Remark 4.2 (1) -/

/-- **Remark 4.2 (1)** (`rmk:relative_perfects1`): an `f`-perfect object of `D_qc(Y)` lies in
`D^b_qc(Y)` (take `A = 𝒪_X`: `E ⊗^L Lf^*𝒪_X ≅ E ⊗^L 𝒪_Y ≅ E`).  For every morphism `f`
(Definition 4.1).

Source statement: Any object $E\in D_{\operatorname{qc}}(Y)$ which is $f$-perfect belongs to
$D^b_{\operatorname{qc}}(Y)$. -/
@[paper GL26 "rmk:relative_perfects1"]
theorem dbqc_of_isRelativelyPerfect {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS Y}
    (hE : IsRelativelyPerfect f E) : Dbqc Y E :=
  Perfectness.dbqc_of_iso
    (((tensor Y).obj E).mapIso (smallEtaleDerivedPullbackUnitIso B S hS f) ≪≫
      (smallEtaleDerivedTensorProduct B S hS Y).unitIso E)
    (hE.dbqc_tensorObj_pull (Perfectness.dbqc_structureDerived X))

/-- **Remark 5.2** (`rmk:quasi-perfect_morphisms`): a morphism `f : Y ⟶ X` is quasi-perfect (`Rf_*`
sends perfect complexes to perfect complexes) iff `𝒪_Y` is `f`-quasi-perfect (Definition 5.1), since
`𝒪_Y ⊗^L P ≅ P` (`RelativelyQuasiPerfect.leftUnitIso`).

Source statement: Recall that $f$ is \textbf{quasi-perfect} if $\mathbf{R}f_\ast$ sends perfect
complexes to perfect complexes \cite{Lipman/Neeman:2007}. Hence, $f$ is quasi-perfect if, and only
if, $\mathcal{O}_Y$ is $f$-quasi-perfect. -/
@[paper GL26 "rmk:quasi-perfect_morphisms"]
theorem isQuasiPerfectHom_iff_isQuasiPerfect_structureDerived {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) : IsQuasiPerfectHom f ↔ IsQuasiPerfect f (structureDerived Y) :=
  ⟨fun h ↦ isQuasiPerfect_iff.2
    ⟨AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule (X := Y.1) (hX := Y.2),
    fun P hP ↦
      RingedSite.IsPerfect.of_iso _ (h.perf_push hP)
        ((push f).mapIso (RelativelyQuasiPerfect.leftUnitIso P).symm)⟩,
    fun h ↦ isQuasiPerfectHom_iff.2 fun P hP ↦
      RingedSite.IsPerfect.of_iso _ (h.perf_push_tensorObj hP)
        ((push f).mapIso (RelativelyQuasiPerfect.leftUnitIso P))⟩

end DCAG.RelativelyPerfect
