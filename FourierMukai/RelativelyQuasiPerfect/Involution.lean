/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullback
import FourierMukai.RelativelyQuasiPerfect.StructureQc
import FourierMukai.RelativelyQuasiPerfect.Zero
import FourierMukai.RelativelyQuasiPerfect.BidualityPush
import FourierMukai.BaseChange.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedDualExactPairing

/-!
# GL26 Proposition 5.16

Guisado Villalgordo–Lank (GL26), §5, **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`):
for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`
`f`-quasi-perfect, the canonical morphism

`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)`

is an isomorphism.  **Proved** (`isIso_bidualNu_of_isQuasiPerfect`).

## The canonical morphism

`bidualNu`: with `ω = f^×𝒪_X` and `M = 𝐑𝓗om(E, ω)`, the morphism corresponding to the identity of
`M` under `Hom(E, 𝐑𝓗om(M, ω)) ≅ Hom(E ⊗ M, ω) ≅ Hom(M ⊗ E, ω) ≅ Hom(M, 𝐑𝓗om(E, ω))` (GL26's
definition: tensor/hom, the switch, tensor/hom).  `𝐑𝓗om` is the internal Hom of `D_qc(Y)`
(`qcHom adjY`, a coherator `adjY` of `Y`, Lemma 2.11), with the adjunction
`- ⊗^L K ⊣ 𝐑𝓗om(K, -)` (`tensorQcRightQcHomAdj`); the switch is the symmetry of Stacks 0FPT
(`braidQc_hom_app`).

## Proof (GL26's)

* `Rf_*(- ⊗^L P)` reflects isomorphisms of `D_qc(Y)` for a compact generator `P`
  (`isIso_of_isIso_pushTensor`: the cone of a morphism whose image is invertible is sent to zero,
  hence is zero by Lemma 5.13).  So `ν` is invertible as soon as `Rf_*(ν ⊗^L P)` is
  (`isIso_bidualNu_of_isQuasiPerfect`).
* `Rf_*(ν ⊗^L P)` is invertible for `P` perfect (`isIso_pushQc_map_tensorQcRight_bidualNu`): the
  categorical theorem `isIso_map_whiskerLeft_of_biduality` (`BidualityPush.lean`) for
  `Lf^* ⊣ Rf_* ⊣ f^×` on `D_qc`, with `P` and `Rf_*(P ⊗^L E)` dualizable because perfect
  (Stacks 0FPV; `E` is `f`-quasi-perfect).  It replaces GL26's two identifications
  (`ν_E ⊗ P ≅ ν_{E ⊗ P}`, and `Rf_*ν_{E ⊗ P}` as the biduality morphism of `Rf_*(E ⊗ P)` up to
  Lemma 5.9) by the universal property of internal Homs.

## Implementation notes

More general than the manuscript: GL26 takes `f` a morphism of quasi-compact quasi-separated
algebraic spaces; the Lean `f` satisfies `IsQcqsHom` (`Y` quasi-compact quasi-separated, `X`
quasi-separated, `f` quasi-compact quasi-separated), so `X` need not be quasi-compact. The proof
uses compact generators of `D_qc(Y)` only.

## Inputs

AxiomMath theorems only, as tagged inputs already in the tree: those of Lemma 5.13
(`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`,
`AlgebraicGeometry.Space.triangEnvelope_singleton_eq_isPerfect_of_supported`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`,
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`), Stacks 09IY through
`exists_isCompactGeneratorQc` (`AlgebraicGeometry.Space.exists_isPerfect_generator_of_supported`),
those of `isIso_tensorComparisonQc_of_perf`
(`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`,
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`,
`AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`),
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`.

## Non-vacuity

`isIso_bidualNu_zero` (the zero object is `f`-quasi-perfect); `IsQcqsHom` and coherators exist for
`f = 𝟙` on an affine space (`isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`,
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The canonical morphism `ν` -/

section Nu

variable {hZ : B.Contains (⊤_ Scheme.{u})} {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
  (hf : IsQcqsHom hZ f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)

/-- `ω = f^×𝒪_X ∈ D_qc(Y)`. -/
def dualizingQc : (Dqc Y).FullSubcategory :=
  (upperTimes f hf).obj (structureQcObj X)

/-- **The canonical morphism of Proposition 5.16** (`prop:ballard_quasi_perfect_involution`)
`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, ω), ω)`, `ω = f^×𝒪_X`: the adjunct, for
`- ⊗^L M ⊣ 𝐑𝓗om(M, -)` with `M = 𝐑𝓗om(E, ω)`, of `E ⊗^L M ≅ M ⊗^L E ⟶ ω` (the symmetry of `⊗^L`
followed by the evaluation, the counit of `- ⊗^L E ⊣ 𝐑𝓗om(E, -)`); i.e. the morphism corresponding
to the identity of `M` under GL26's chain of adjunctions. -/
def bidualNu (E : (Dqc Y).FullSubcategory) :
    E ⟶ (qcHom adjY ((qcHom adjY E).obj (dualizingQc f hf))).obj
      (dualizingQc f hf) :=
  (tensorQcRightQcHomAdj adjY ((qcHom adjY E).obj (dualizingQc f hf))).homEquiv
    E (dualizingQc f hf)
    ((braidQc E).hom.app _ ≫
      (tensorQcRightQcHomAdj adjY E).counit.app (dualizingQc f hf))

end Nu

/-! ### `Rf_*(- ⊗^L P)` reflects isomorphisms -/

section Conservative

/-- **`Rf_*(- ⊗^L P)` reflects isomorphisms** (GL26, proof of Proposition 5.16, from Lemma 5.13
`lem:zero_iff_pushforward_zero`): for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated
algebraic spaces and `P` a compact generator of `D_qc(Y)`, a morphism `g` of `D_qc(Y)` is invertible
if `Rf_*(g ⊗^L P)` is.  The cone of `g` is sent to the cone of `Rf_*(g ⊗^L P)`, which is zero, so it
is zero by Lemma 5.13. -/
theorem isIso_of_isIso_pushTensor (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (P : (Dqc Y).FullSubcategory) (hP : IsCompactGeneratorQc (Y := Y) P)
    {A A' : (Dqc Y).FullSubcategory} (g : A ⟶ A')
    (h : IsIso ((tensorQcRight P ⋙ pushQc f hf.qc hf.qs).map g)) : IsIso g := by
  have := Dqc_isTriangulated X
  have := Dqc_isTriangulated Y
  obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle g
  have hΦ := (tensorQcRight P ⋙ pushQc f hf.qc hf.qs).map_distinguished _ hT
  have h₀ : IsZero ((tensorQcRight P ⋙ pushQc f hf.qc hf.qs).obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ hΦ).2 h
  have hD : IsZero ((push f).obj (tensorObj Z.obj (qcObj P))) := (Dqc X).ι.map_isZero h₀
  have hZ₀ : IsZero Z := IsZero.of_full_of_faithful_of_isZero (Dqc Y).ι Z
    ((isZero_iff_isZero_push_tensorObj hZ f hf P hP Z.obj
        Z.property).2 hD)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ₀

end Conservative

/-! ### The pushed-forward step -/

section Push

open CategoryTheory.MonoidalCategory

/-- The symmetry `braidQc` of `⊗^L` on `D_qc` is the braiding of the symmetric monoidal structure
`symmetricDqc` (both are the commutativity constraint of Stacks 0FPT). -/
theorem braidQc_hom_app {X : AlgebraicSpaces B S hS} (E M : (Dqc X).FullSubcategory) :
    letI := Mates.monoidalDqc X
    letI := (Mates.symmetricDqc X).toBraidedCategory
    (braidQc E).hom.app M = (β_ E M).hom := by
  let _ := Mates.monoidalDqc X
  let _ := (Mates.symmetricDqc X).toBraidedCategory
  apply ObjectProperty.hom_ext
  change ((tensorBraiding X).hom.app E.obj).app M.obj =
    (@BraidedCategory.braiding (D B S hS X) _ (Mates.monoidalD X)
      (Mates.symmetricD X).toBraidedCategory E.obj M.obj).hom
  rw [Mates.braiding_symmetricD]
  rfl

set_option maxRecDepth 8000 in
/-- `ν` is the biduality morphism: `ν ▷ 𝐑𝓗om(E, ω)` followed by the evaluation of
`𝐑𝓗om(𝐑𝓗om(E, ω), ω)` is the braiding followed by the evaluation of `𝐑𝓗om(E, ω)`. -/
theorem bidualNu_whiskerRight_counit {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) :
    letI := Mates.monoidalDqc Y
    letI := (Mates.symmetricDqc Y).toBraidedCategory
    bidualNu f hf adjY E ▷ (qcHom adjY E).obj (dualizingQc f hf) ≫
        (tensorQcRightQcHomAdj adjY ((qcHom adjY E).obj
          (dualizingQc f hf))).counit.app (dualizingQc f hf) =
      (β_ E ((qcHom adjY E).obj (dualizingQc f hf))).hom ≫
        (tensorQcRightQcHomAdj adjY E).counit.app (dualizingQc f hf) := by
  let _ := Mates.monoidalDqc Y
  let _ := (Mates.symmetricDqc Y).toBraidedCategory
  rw [← braidQc_hom_app]
  have h := ((tensorQcRightQcHomAdj adjY ((qcHom adjY E).obj
    (dualizingQc f hf))).homEquiv E (dualizingQc f hf)).symm_apply_apply
      ((braidQc E).hom.app _ ≫
        (tensorQcRightQcHomAdj adjY E).counit.app (dualizingQc f hf))
  rw [Adjunction.homEquiv_counit] at h
  exact h

set_option maxRecDepth 8000 in
/-- **The pushed-forward step of Proposition 5.16** (`prop:ballard_quasi_perfect_involution`): for
`f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces, `E ∈ D_qc(Y)`
`f`-quasi-perfect and `P ∈ D_qc(Y)` perfect, `Rf_*(ν_E ⊗^L P)` is an isomorphism.  GL26:
`ν_E ⊗ P ≅ ν_{E ⊗ P}`, and `Rf_*(ν_{E ⊗ P})` is, up to the isomorphisms of Lemma 5.9, the
biduality morphism of the perfect object `Rf_*(E ⊗ P)`.  Here: the categorical theorem
`isIso_map_whiskerLeft_of_biduality` (`BidualityPush.lean`) for the monoidal adjunctions
`Lf^* ⊣ Rf_* ⊣ f^×` on `D_qc` (Stacks 08IN for the projection maps,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`), with `P` and `Rf_*(P ⊗^L E)`
dualizable because perfect (Stacks 0FPV, `exactPairingDqc`; `Rf_*(E ⊗^L P)` is perfect because `E`
is `f`-quasi-perfect), and the symmetry of `⊗^L` to pass from `P ⊗^L ν` to `ν ⊗^L P`. -/
theorem isIso_pushQc_map_tensorQcRight_bidualNu {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    (P : (Dqc Y).FullSubcategory) (hP : Perf Y P.obj) :
    IsIso ((tensorQcRight P ⋙ pushQc f hf.qc hf.qs).map (bidualNu f hf adjY E)) := by
  let _ := Mates.monoidalDqc X
  let _ := Mates.monoidalDqc Y
  let _ := (Mates.symmetricDqc X).toBraidedCategory
  let _ := (Mates.symmetricDqc Y).toBraidedCategory
  let hbr := Mates.pullQcBraided f
  let _ : (pullQc f).Monoidal := hbr.toMonoidal
  have : ∀ (I : (Dqc Y).FullSubcategory) (L : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (QuasiPerfect.pullQcPushQcAdj f hf.qc hf.qs) I L) :=
    isIso_projectionMapRight f hf.qc hf.qs
  have : ∀ (K : (Dqc Y).FullSubcategory) (Z : (Dqc X).FullSubcategory),
      IsIso (MonoidalProjectionFormula.projectionFormulaMap
        (QuasiPerfect.pullQcPushQcAdj f hf.qc hf.qs) K Z) :=
    isIso_projectionFormulaMap _
  let _ := Mates.exactPairingDqc P hP
  have hK : Perf X ((pushQc f hf.qc hf.qs).obj ((tensorQc P).obj E)).obj :=
    RingedSite.IsPerfect.of_iso _ (hE.2 P.obj hP)
      ((push f).mapIso (((tensorBraiding Y).app E.obj).app P.obj))
  let _ : ExactPairing ((pushQc f hf.qc hf.qs).obj (P ⊗ E)) (Mates.dualQc _ hK) :=
    Mates.exactPairingDqc _ hK
  have key := isIso_map_whiskerLeft_of_biduality
    (QuasiPerfect.pullQcPushQcAdj f hf.qc hf.qs)
    (upperTimesAdj f hf) P (Mates.dualQc P hP)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY E) _)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY _) _)
    (bidualNu f hf adjY E)
    (bidualNu_whiskerRight_counit f hf adjY E) (Mates.dualQc _ hK)
  have hnat := (braidQc P).hom.naturality (bidualNu f hf adjY E)
  have : (tensorQcRight P).map (bidualNu f hf adjY E) =
      inv ((braidQc P).hom.app E) ≫ (tensorQc P).map
        (bidualNu f hf adjY E) ≫ (braidQc P).hom.app _ := by
    rw [hnat, IsIso.inv_hom_id_assoc]
  change IsIso ((pushQc f hf.qc hf.qs).map
    ((tensorQcRight P).map (bidualNu f hf adjY E)))
  rw [this, Functor.map_comp, Functor.map_comp]
  have : IsIso ((pushQc f hf.qc hf.qs).map
      ((tensorQc P).map (bidualNu f hf adjY E))) := key
  infer_instance

end Push

/-! ### Proposition 5.16 -/

section Final

variable {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`).  Let `f : Y ⟶ X` be a morphism
satisfying the hypotheses of Stacks 0E55 (`IsQcqsHom`: `Y` quasi-compact quasi-separated, `X`
quasi-separated) and `E ∈ D_qc(Y)` `f`-quasi-perfect.  Then the canonical morphism
`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)` (`bidualNu`, with the internal Hom of `D_qc(Y)` for any
coherator `adjY`) is an isomorphism.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect, then the canonical morphism
$\nu\colon E \to \mathbf{R}\mathcal{H}om(\mathbf{R}\mathcal{H}om(E,f^\times \mathcal{O}_{X}),
f^\times \mathcal{O}_{X})$ is an isomorphism.

The printed statement is the case of a morphism of quasi-compact quasi-separated spaces, for which
`hf` is `Duality.isQcqsHom_of_qcqs`; `X` need not be quasi-compact (module docstring). -/
@[paper GL26 "prop:ballard_quasi_perfect_involution"]
theorem isIso_bidualNu_of_isQuasiPerfect {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom hZ f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj) :
    IsIso (bidualNu f hf adjY E) := by
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc Y hf.srcQc hZ hf.srcQs
  exact isIso_of_isIso_pushTensor hZ f hf (P : (Dqc Y).FullSubcategory) hP _
    (isIso_pushQc_map_tensorQcRight_bidualNu f hf adjY E hE P
      ((isCompactAb_iff_perf hf.srcQc hf.srcQs P).1
        ((Stacks.isCompactObject_iff_sumUniverse_isCompactAb (P : (Dqc Y).FullSubcategory)).1
          hP.1)))

open ZeroObject in
/-- **Non-vacuity of Proposition 5.16** (CLAUDE.md, step 5): the zero object is `f`-quasi-perfect,
so `isIso_bidualNu_of_isQuasiPerfect` applies to it; together with
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity` (a morphism `𝟙` of a
quasi-compact quasi-separated affine space satisfying `IsQcqsHom`, with a coherator), all its
hypotheses are met. -/
theorem isIso_bidualNu_zero {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q) :
    IsIso (bidualNu f hf adjY ⟨0, Dqc_of_isZero (isZero_zero _)⟩) :=
  isIso_bidualNu_of_isQuasiPerfect f hf adjY _ (isQuasiPerfect_of_isZero f (isZero_zero _))

end Final

end RelativeFM.Spaces.QuasiPerfectRest
