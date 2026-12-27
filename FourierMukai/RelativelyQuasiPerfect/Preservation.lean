/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.CompactGenerator
public import FourierMukai.RelativelyQuasiPerfect.Zero
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.DistinguishedTrianglesGeneral

/-!
# GL26 Proposition 5.6: `p₂`-quasi-perfect kernels are those preserving perfect objects

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`):

* **Proposition 5.6** (`prop:preservation_of_perfect`): let `S` be a quasi-compact quasi-separated
  algebraic space, `f_i : Y_i ⟶ S` morphisms of quasi-compact quasi-separated algebraic spaces and
  `p_i` the projections of `Y₁ ×_S Y₂`.  For `E ∈ D_qc(Y₁ ×_S Y₂)`: `E` is `p₂`-quasi-perfect iff
  `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)` (`isQuasiPerfect_snd_iff_perf_transformOver_obj`).

## Main results

`isQuasiPerfect_snd_iff_perf_transformOver_obj`, GL26's statement, from GL26 Lemma 5.4
(`lem:neeman2023cor5_10`, the box product of compact generators is a compact generator,
`RelativelyQuasiPerfect.isCompactGeneratorQc_boxObj`).  The implication (1) ⇒ (2)
(`perf_transformOver_obj_of_isQuasiPerfect_snd`) does not use it.

`perf_push_tensorObj_boxObj`: `Rp₂_*(E ⊗^L (Lp₁^*A₁ ⊗^L Lp₂^*A₂)) ≅ Φ_E(A₁) ⊗^L A₂` is perfect if
`A₁`, `A₂` and `Φ_E(A₁)` are perfect.

`isQuasiPerfect_of_compactGenerator`: for a quasi-compact quasi-separated morphism `f : Y ⟶ X` of
quasi-compact quasi-separated spaces, `E ∈ D_qc(Y)` is `f`-quasi-perfect as soon as
`Rf_*(E ⊗^L G)` is perfect for one compact generator `G` of `D_qc(Y)` (the thick-envelope step of
the proof below; used again for GL26 Proposition 12.8,
`FourierMukai/Openness/Locus/RelativelyPerfect.lean`).

## Implementation notes

### Proof

(1) ⇒ (2): `Lp₁^*` preserves perfect objects, and `Φ_E(A) = Rp₂_*(Lp₁^*A ⊗^L E)`.

(2) ⇒ (1): the objects `Q ∈ D_qc(Y₁ ×_S Y₂)` with `Rp₂_*(E ⊗^L Q)` perfect form a thick
subcategory (`pushTensorPerfZ`: perfect objects are stable under shifts and extensions, Stacks
08G9 via AxiomMath's `isPerfect_shift_general`, `isPerfect_obj₂_of_distinguished_general`, and
under retracts, being the compact objects of `D_qc(Y₂)`, Stacks 09M8).  It contains the box
product `G = Lp₁^*G₁ ⊗^L Lp₂^*G₂` of compact generators `G_i` of `D_qc(Y_i)` (Stacks 09IY), since
`Rp₂_*(E ⊗^L G) ≅ Φ_E(G₁) ⊗^L G₂` (associativity and symmetry of `⊗^L` and the projection formula,
Stacks 08IN) is perfect (09JB).  By Lemma 5.4, `G` is a compact generator of
`D_qc(Y₁ ×_S Y₂)`, so its thick envelope is `Perf(Y₁ ×_S Y₂)` (Stacks 0GFD with 0AED), and
the property holds for every perfect object.

### Formal statements

`Φ_E` is `transformOver f₁ f₂ E` on all of `D(𝒪_{Y₁})`; perfect objects lie in `D_qc`.

The proofs use Lemma 5.4 (`RelativelyQuasiPerfect.isCompactGeneratorQc_boxObj`) and AxiomMath's
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`,
`AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`,
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`,
`AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`,
`AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source`,
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact`,
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`,
`AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse`,
`AlgebraicGeometry.Space.exists_isPerfect_generator_of_supported`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`,
`AlgebraicGeometry.Space.triangEnvelope_singleton_eq_isPerfect_of_supported`.

## References

* [GL26] Propositions 5.6 and 12.8, Lemma 5.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08IN, 09IY, 09M8, 0GFD.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space Opposite ZeroObject FourierMukai.WeakApproximability

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The objects `Q` with `Rf_*(E ⊗^L Q)` perfect -/

section Kernel

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y)

/-- The objects `Q` of `D(𝒪_Y)` with `Rf_*(E ⊗^L Q)` perfect. -/
def pushTensorPerf : ObjectProperty (D B S hS Y) :=
  fun Q ↦ Perf X ((push f).obj (tensorObj E Q))

instance : (pushTensorPerf f E).IsClosedUnderIsomorphisms where
  of_iso e h := RingedSite.IsPerfect.of_iso _ h ((push f).mapIso (((tensor Y).obj E).mapIso e))

instance : (pushTensorPerf f E).ContainsZero where
  exists_zero := ⟨0, isZero_zero _,
    Perf_of_isZero (isZero_push_obj f (isZero_tensorObj_right E (isZero_zero _)))⟩

instance : (pushTensorPerf f E).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun Q (h : Perf X ((push f).obj (tensorObj E Q))) ↦ by
    let _ := (smallEtaleDerivedTensorProduct B S hS Y).commShift_right E
    let _ : (push f).CommShift ℤ := instCommShiftPush f
    change Perf X ((push f).obj (tensorObj E (Q⟦a⟧)))
    exact RingedSite.IsPerfect.of_iso _ (RingedSite.isPerfect_shift_general _ h a)
      ((push f).mapIso
        ((((smallEtaleDerivedTensorProduct B S hS Y).tensor.obj E).commShiftIso a).app Q) ≪≫
        ((push f).commShiftIso a).app _).symm⟩

instance : (pushTensorPerf f E).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ ↦ by
    have hT₁ := ((smallEtaleDerivedTensorProduct B S hS Y).exact_right E).map_distinguished T hT
    have hT₂ := (push_isTriangulated f).map_distinguished _ hT₁
    exact RingedSite.isPerfect_obj₂_of_distinguished_general (smallEtaleRingedSite B S hS X.1 X.2)
      _ hT₂ h₁ h₃)

instance : (pushTensorPerf f E).IsTriangulated where

/-- The same property on `D_{qc,|Y|}(Y)`. -/
def pushTensorPerfZ : ObjectProperty (DqcZ Y Set.univ) :=
  fun Q ↦ pushTensorPerf f E ((ιZ Y Set.univ).obj Q)

instance : (pushTensorPerfZ f E).IsClosedUnderIsomorphisms where
  of_iso e h := (pushTensorPerf f E).prop_of_iso ((ιZ Y Set.univ).mapIso e) h

instance : (pushTensorPerfZ f E).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (pushTensorPerf f E).prop_of_isZero
    ((ιZ Y Set.univ).map_isZero (isZero_zero _))⟩

instance : (pushTensorPerfZ f E).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun Q h ↦ (pushTensorPerf f E).prop_of_iso
    (((ιZ Y Set.univ).commShiftIso a).app Q).symm ((pushTensorPerf f E).le_shift a _ h)⟩

instance :
    (pushTensorPerfZ f E).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ ↦
    (pushTensorPerf f E).ext_of_isTriangulatedClosed₂ _
      ((ιZ Y Set.univ).map_distinguished T hT) h₁ h₃)

instance :
    (pushTensorPerfZ f E).IsTriangulated where

/-- **Retracts**: for `X` quasi-compact quasi-separated, `f` quasi-compact quasi-separated and
`E ∈ D_qc(Y)`, the property is stable under retracts, perfect objects of `D_qc(X)` being its
compact objects (Stacks 09M8), which are stable under retracts. -/
theorem isStableUnderRetracts_pushTensorPerfZ
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (hE : Dqc Y E) :
    (pushTensorPerfZ f E).IsStableUnderRetracts where
  of_retract {Q Q'} r h := by
    have := (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS)
      X.1 X.2
    let F : DqcZ Y Set.univ ⥤ D B S hS X :=
      ιZ Y Set.univ ⋙ (tensor Y).obj E ⋙ push f
    have hq : ∀ R : DqcZ Y Set.univ, Dqc X (F.obj R) := fun R ↦
      AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs _
        (AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y E _ hE R.obj.property)
    let R : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 := ⟨F.obj Q, hq Q⟩
    let R' : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 := ⟨F.obj Q', hq Q'⟩
    have hR' : IsCompactObject.{u} R' := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X
      hXqc hXqs R').2 h
    have hR : IsCompactObject.{u} R := isCompactObject_of_retract hR'
      (ObjectProperty.homMk (F.map r.i)) (ObjectProperty.homMk (F.map r.r))
      (ObjectProperty.hom_ext _ (by
        change F.map r.i ≫ F.map r.r = 𝟙 _
        rw [← F.map_comp, r.retract, F.map_id]))
    exact (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs R).1 hR

end Kernel

/-! ### Quasi-perfectness is tested on one compact generator -/

section Generator

/-- **Quasi-perfectness is tested on one compact generator** (for GL26 Proposition 5.6,
`prop:preservation_of_perfect`, and Proposition 12.8, `prop:relatively_perfect_locus`): let
`f : Y ⟶ X` be a quasi-compact quasi-separated morphism of quasi-compact quasi-separated algebraic
spaces, `E ∈ D_qc(Y)` and `G` a compact generator of `D_qc(Y)`.  If `Rf_*(E ⊗^L G)` is perfect, then
`E` is `f`-quasi-perfect.

The objects `Q` with `Rf_*(E ⊗^L Q)` perfect form a thick subcategory (`pushTensorPerfZ`)
containing `G`, whose thick envelope is `Perf(Y)` (Stacks 0GFD with 0AED). -/
theorem isQuasiPerfect_of_compactGenerator {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    {E : D B S hS Y} (hE : Dqc Y E)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) (hG : IsCompactGeneratorQc G)
    (h : Perf X ((push f).obj (tensorObj E (qcObj G)))) : IsQuasiPerfect f E := by
  refine isQuasiPerfect_iff.2 ⟨hE, fun P hP ↦ ?_⟩
  have := isStableUnderRetracts_pushTensorPerfZ f E hXqc hXqs hfqc
    hfqs hE
  have hT : IsClosed (Set.univ : Set (points B S hS Y.1)) := isClosed_univ
  have hTc : _root_.IsCompact (Set.univ : Set (points B S hS Y.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  have hGp : Perf Y (qcObj G) := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hYqc hYqs
    G).1 hG.isCompactObject
  let G' : DqcZ Y Set.univ := ⟨G, fun _ ↦ Set.subset_univ _⟩
  have hGg : IsZeroDetecting G' :=
    isZeroDetecting_of_detects Y Set.univ G' fun E _ ↦ hG.isZero E.obj E.property
  -- the thick envelope of `G` is `Perf(Y)`
  have henv := triangEnvelope_singleton_eq_isCompactObject Y hYqc hYqs
    Set.univ hT hTc G' hGp hGg
  have hle : (ObjectProperty.singleton G').triangEnvelope ≤ pushTensorPerfZ f E := by
    rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
    exact h
  let P' : DqcZ Y Set.univ := ⟨⟨P, AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB
    Y P hP⟩, fun _ ↦ Set.subset_univ _⟩
  have hP' : IsCompactObject.{u} P' :=
    (AlgebraicSpace.isCompactObject_iff_isPerfect Y hYqc hYqs Set.univ hT hTc P').2 hP
  exact hle P' (by rw [henv]; exact hP')

end Generator

/-! ### Proposition 5.6 -/

section Proposition

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- `Φ_E(A) ≅ Rp₂_*(E ⊗^L Lp₁^*A)`: the symmetry of `⊗^L`. -/
def transformObjIso (E : D B S hS (pullback f₁ f₂)) (A : D B S hS Y₁) :
    (transformOver f₁ f₂ E).obj A ≅
      (push (pullback.snd f₁ f₂)).obj (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A)) :=
  (push (pullback.snd f₁ f₂)).mapIso
    (((tensorBraiding _).app ((pull (pullback.fst f₁ f₂)).obj A)).app E)

/-- **Proposition 5.6, (1) ⇒ (2)** (`prop:preservation_of_perfect`): if `E` is
`p₂`-quasi-perfect, then `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`. -/
theorem perf_transformOver_obj_of_isQuasiPerfect_snd
    {E : D B S hS (pullback f₁ f₂)} (hE : IsQuasiPerfect (pullback.snd f₁ f₂) E)
    (A : D B S hS Y₁) (hA : Perf Y₁ A) : Perf Y₂ ((transformOver f₁ f₂ E).obj A) :=
  RingedSite.IsPerfect.of_iso _ (hE.perf_push_tensorObj
    (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback (pullback.fst f₁ f₂) A hA))
    (transformObjIso f₁ f₂ E A).symm

/-- `Rp₂_*(E ⊗^L (Lp₁^*A₁ ⊗^L Lp₂^*A₂)) ≅ Φ_E(A₁) ⊗^L A₂` is perfect if `A₁`, `A₂` and `Φ_E(A₁)`
are perfect, for `p₂` quasi-compact and quasi-separated and `E ∈ D_qc(Y₁ ×_{S'} Y₂)`: the
associativity of `⊗^L` and the projection formula (Stacks 08IN, AxiomMath's
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`). -/
theorem perf_push_tensorObj_boxObj
    (hp₂qc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂qs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    {E : D B S hS (pullback f₁ f₂)} (hE : Dqc _ E) {A₁ : D B S hS Y₁} (hA₁ : Perf Y₁ A₁)
    {A₂ : D B S hS Y₂} (hA₂ : Perf Y₂ A₂) (h : Perf Y₂ ((transformOver f₁ f₂ E).obj A₁)) :
    Perf Y₂ ((push (pullback.snd f₁ f₂)).obj (tensorObj E (boxObj f₁ f₂ A₁ A₂))) := by
  have hΦ : Perf Y₂ ((push (pullback.snd f₁ f₂)).obj
      (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A₁))) :=
    RingedSite.IsPerfect.of_iso _ h (transformObjIso f₁ f₂ E _)
  have hM : Dqc (pullback f₁ f₂) (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A₁)) :=
    AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor (pullback f₁ f₂) E _ hE
      (AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB (pullback f₁ f₂) _
        (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback
          (pullback.fst f₁ f₂) _ hA₁))
  have hproj := isIso_smallEtaleProjectionFormulaMap B S hS (pullback.snd f₁ f₂) hp₂qc hp₂qs _ hM
    A₂ (AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB Y₂ _ hA₂)
  refine RingedSite.IsPerfect.of_iso _ (perf_tensorObj hΦ hA₂)
    (@asIso _ _ _ _ _ hproj ≪≫ (push (pullback.snd f₁ f₂)).mapIso ?_)
  exact tensorAssocIso E _ _

/-- **Proposition 5.6** (`prop:preservation_of_perfect`), from Lemma 5.4
(`RelativelyQuasiPerfect.isCompactGeneratorQc_boxObj`; module docstring).  Let `S'` be a
quasi-compact quasi-separated algebraic space and `f_i : Y_i ⟶ S'` morphisms from quasi-compact
quasi-separated spaces.  For `E ∈ D_qc(Y₁ ×_{S'} Y₂)`, `E` is `p₂`-quasi-perfect iff
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`.

Source statement: Let $S$ be a quasi-compact quasi-separated algebraic space. Suppose $f_1\colon Y_1
\to S$ and $f_2\colon Y_2 \to S$ are morphisms of quasi-compact quasi-separated algebraic spaces.
Denote by $p_i\colon Y_1 \times_{S} Y_2 \to Y_i$ the natural projection. For any $E\in
D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$, the following are equivalent: (1) $E$ is
$p_2$-quasi-perfect (2) $\Phi_E (\operatorname{Perf}(Y_1))\subseteq \operatorname{Perf}(Y_2)$. -/
@[paper GL26 "prop:preservation_of_perfect"]
theorem isQuasiPerfect_snd_iff_perf_transformOver_obj
    (hS'qc : IsQuasiCompactSpace B S hS S'.1) (hS'qs : IsQuasiSeparatedSpace S')
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsQuasiSeparatedSpace Y₁)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsQuasiSeparatedSpace Y₂)
    (E : D B S hS (pullback f₁ f₂)) (hE : Dqc _ E) :
    IsQuasiPerfect (pullback.snd f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A) := by
  refine ⟨fun h ↦ perf_transformOver_obj_of_isQuasiPerfect_snd f₁ f₂ h, fun h ↦ ?_⟩
  obtain ⟨hWqc, hWqs⟩ := pullback_isQcqs f₁ f₂ hS'qs hY₁qc hY₁qs hY₂qc hY₂qs
  have hp₂qc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom :=
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) B.contains_terminal Y₂.2
      hY₂qs hWqc
      (pullback.snd f₁ f₂).hom
  have hp₂qs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom :=
    (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS)
      B.contains_terminal
      (pullback f₁ f₂).2 hWqs (pullback.snd f₁ f₂).hom
  -- compact generators and the box product
  obtain ⟨G₁, hG₁⟩ := exists_isCompactGeneratorQc Y₁ hY₁qc hY₁qs
  obtain ⟨G₂, hG₂⟩ := exists_isCompactGeneratorQc Y₂ hY₂qc hY₂qs
  obtain ⟨hGq, hG⟩ := isCompactGeneratorQc_boxObj f₁ f₂ hS'qc hS'qs hY₁qc hY₁qs
      hY₂qc hY₂qs G₁ G₂ hG₁ hG₂
  have hG₁p : Perf Y₁ (qcObj G₁) := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y₁ hY₁qc
    hY₁qs G₁).1 hG₁.isCompactObject
  have hG₂p : Perf Y₂ (qcObj G₂) := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y₂ hY₂qc
    hY₂qs G₂).1 hG₂.isCompactObject
  have hbox := perf_push_tensorObj_boxObj f₁ f₂ hp₂qc hp₂qs hE hG₁p hG₂p (h _ hG₁p)
  -- hence every perfect object of `D_qc(Y₁ ×_{S'} Y₂)` (`isQuasiPerfect_of_compactGenerator`)
  exact isQuasiPerfect_of_compactGenerator
    (pullback.snd f₁ f₂) hWqc hWqs hY₂qc hY₂qs hp₂qc hp₂qs hE ⟨_, hGq⟩ hG hbox

end Proposition

end FourierMukai.RelativelyQuasiPerfect
