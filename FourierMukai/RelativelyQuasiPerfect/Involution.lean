/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullback
public import FourierMukai.IntegralTransform.Kernels.Basic
public import FourierMukai.RelativelyQuasiPerfect.Zero
public import FourierMukai.RelativelyQuasiPerfect.PushforwardBiduality
public import FourierMukai.BaseChange.CubeIsomorphisms
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedDualExactPairing

/-!
# GL26 Proposition 5.16

Guisado Villalgordo–Lank (GL26), §5, **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`):
for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`
`f`-quasi-perfect, the canonical morphism

`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)`

is an isomorphism.  **Proved** (`isIso_bidualNu_of_isQuasiPerfect`).

## Main definitions

* `FourierMukai.RelativelyQuasiPerfect.dualizingQc`: `ω = f^×𝒪_X ∈ D_qc(Y)`.
* `FourierMukai.RelativelyQuasiPerfect.bidualNu`: the canonical morphism of Proposition 5.16
  (`prop:ballard_quasi_perfect_involution`): `ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, ω), ω)`, `ω = f^×𝒪_X`: the
  adjunct, for `- ⊗^L M ⊣ 𝐑𝓗om(M, -)` with `M = 𝐑𝓗om(E, ω)`, of `E ⊗^L M ≅ M ⊗^L E ⟶ ω` (the
  symmetry of `⊗^L` followed by the evaluation, the counit of `- ⊗^L E ⊣ 𝐑𝓗om(E, -)`); i.e. the
  morphism corresponding to the identity of `M` under GL26's chain of adjunctions.

## Main results

* `FourierMukai.RelativelyQuasiPerfect.isIso_of_isIso_pushTensor`: `Rf_*(- ⊗^L P)` reflects
  isomorphisms (from [GL26, Lemma 5.13], `lem:zero_iff_pushforward_zero`): for `f : Y ⟶ X` a
  morphism of quasi-compact quasi-separated algebraic spaces and `P` a compact generator of
  `D_qc(Y)`, a morphism `g` of `D_qc(Y)` is invertible if `Rf_*(g ⊗^L P)` is.
* `FourierMukai.RelativelyQuasiPerfect.nonempty_tensorQcRight_iso_of_distinguished`: `cone(ν_E)
  ⊗^L P ≅ cone(ν_{E ⊗^L P})` ([GL26, proof of Proposition 5.16]) for `P ∈ D_qc(Y)` perfect: if `Z`
  completes the canonical morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)` to a distinguished triangle and `Z'`
  that of `E ⊗^L P`, then `Z ⊗^L P ≅ Z'`.
* `FourierMukai.RelativelyQuasiPerfect.isIso_pushQc_map_bidualNu_of_perf`: `Rf_*(ν_M)` is an
  isomorphism when `Rf_*M` is perfect ([GL26, proof of Proposition 5.16]).
* `FourierMukai.RelativelyQuasiPerfect.isIso_bidualNu_of_isQuasiPerfect`: Proposition 5.16
  (`prop:ballard_quasi_perfect_involution`): let `f : Y ⟶ X` be a morphism satisfying the
  hypotheses of Stacks 0E55 (`IsQcqsHom`: `Y` quasi-compact quasi-separated, `X` quasi-separated)
  and `E ∈ D_qc(Y)` `f`-quasi-perfect; then the canonical morphism `ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X),
  f^×𝒪_X)` (`bidualNu`, with the internal Hom of `D_qc(Y)` for any coherator `adjY`) is an
  isomorphism.

## Implementation notes

### The canonical morphism

`bidualNu`: with `ω = f^×𝒪_X` and `M = 𝐑𝓗om(E, ω)`, the morphism corresponding to the identity of
`M` under `Hom(E, 𝐑𝓗om(M, ω)) ≅ Hom(E ⊗ M, ω) ≅ Hom(M ⊗ E, ω) ≅ Hom(M, 𝐑𝓗om(E, ω))` (GL26's
definition: tensor/hom, the switch, tensor/hom).  `𝐑𝓗om` is the internal Hom of `D_qc(Y)`
(`qcHom adjY`, a coherator `adjY` of `Y`, Lemma 2.11), with the adjunction
`- ⊗^L K ⊣ 𝐑𝓗om(K, -)` (`tensorQcRightQcHomAdj`); the switch is the symmetry of Stacks 0FPT
(`braidQc_hom_app`).

### Proof

* For `P` perfect, `ν_E ⊗^L P` is `ν_{E ⊗^L P}` up to an isomorphism of the targets
  (`exists_iso_tensorQcRight_map_qcReflexMap`), `P` being dualizable (Stacks 08JJ, 0A8A).  So
  `cone(ν_E) ⊗^L P ≅ cone(ν_{E ⊗^L P})` (`nonempty_tensorQcRight_iso_of_distinguished`).
* `Rf_*(ν_{E ⊗^L P})`, followed by the isomorphisms of Lemma 5.9 for `E ⊗^L P` and for
  `𝐑𝓗om(E ⊗^L P, ω)`, is the canonical biduality morphism of `Rf_*(E ⊗^L P)`
  (`pushQc_map_qcReflexMapOfAdj`): both have the same adjunct.
* `Rf_*(E ⊗^L P)` is perfect because `E` is `f`-quasi-perfect, so its biduality morphism is an
  isomorphism (`isIso_qcReflexMapOfAdj_of_perf`), and so is `Rf_*(ν_{E ⊗^L P})`
  (`isIso_pushQc_map_bidualNu_of_perf`).
* Hence `Rf_*(cone(ν_E) ⊗^L P) ≅ 0`.  For `P` a compact generator, which is perfect, Lemma 5.13
  (`isZero_iff_isZero_push_tensorObj`) gives `cone(ν_E) ≅ 0`.

The morphism `f` satisfies `IsQcqsHom` (`Y` quasi-compact quasi-separated, `X` quasi-separated, `f`
quasi-compact quasi-separated), so `X` need not be quasi-compact, nor have a coherator.  The proof
uses compact generators of `D_qc(Y)` only, and Lemma 5.9 for arbitrary right adjoints
(`RelativelyQuasiPerfect.pushQcQcHomUpperTimesIsoOfAdj`): the first arguments of the internal Homs
of `D_qc(X)` that occur are perfect, so `𝐑𝓗om(K, -) = - ⊗^L K^∨` (`tensorQcRightAdjOfPerf`).

The proofs use the theorems used for Lemma 5.13
(`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`,
`AlgebraicGeometry.Space.triangEnvelope_singleton_eq_isPerfect_of_supported`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`,
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`), Stacks 09IY through
`exists_isCompactGeneratorQc` (`AlgebraicGeometry.Space.exists_isPerfect_generator_of_supported`),
those of the duality of perfect objects and of Lemma 5.9
(`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`,
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`,
`AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`),
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`.

### Non-vacuity

`FourierMukai.Examples.isIso_bidualNu_zero` (the zero object is `f`-quasi-perfect); `IsQcqsHom` and
coherators exist for `f = 𝟙` on an affine space
(`FourierMukai.Examples.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`,
`FourierMukai.Examples.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`).

## References

* [GL26] Lemmas 5.9 and 5.13, Proposition 5.16.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08JJ, 09IY, 0A8A, 0E55, 0FPT.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

open FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The canonical morphism `ν` -/

section Nu

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
  (hf : IsQcqsHom f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)

/-- The two names of `𝒪_X[0]` as an object of `D_qc(X)` agree. -/
theorem structureSheafQc_eq (X : AlgebraicSpaces B S hS) :
    structureSheafQc X = structureQcObj X :=
  rfl

/-- `ω = f^×𝒪_X ∈ D_qc(Y)`. -/
def dualizingQc : (Dqc Y).FullSubcategory :=
  (upperTimes f hf).obj (structureQcObj X)

/-- `ω = f^×𝒪_X`, by definition. -/
theorem dualizingQc_eq : dualizingQc f hf = (upperTimes f hf).obj (structureQcObj X) :=
  rfl

/-- `ω = f^×𝒪_X`, for `𝒪_X` as the object `structureSheafQc X` of `D_qc(X)`. -/
theorem dualizingQc_eq_upperTimes_structureSheafQc :
    dualizingQc f hf = (upperTimes f hf).obj (structureSheafQc X) :=
  rfl

/-- **The canonical morphism of Proposition 5.16** (`prop:ballard_quasi_perfect_involution`)
`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, ω), ω)`, `ω = f^×𝒪_X`: the adjunct, for
`- ⊗^L M ⊣ 𝐑𝓗om(M, -)` with `M = 𝐑𝓗om(E, ω)`, of `E ⊗^L M ≅ M ⊗^L E ⟶ ω` (the symmetry of `⊗^L`
followed by the evaluation, the counit of `- ⊗^L E ⊣ 𝐑𝓗om(E, -)`); i.e. the morphism corresponding
to the identity of `M` under GL26's chain of adjunctions. -/
def bidualNu (E : (Dqc Y).FullSubcategory) :
    E ⟶ (qcHom adjY ((qcHom adjY E).obj (dualizingQc f hf))).obj
      (dualizingQc f hf) :=
  qcReflexMap adjY E (dualizingQc f hf)

end Nu

/-! ### `Rf_*(- ⊗^L P)` reflects isomorphisms -/

section Conservative

/-- **`Rf_*(- ⊗^L P)` reflects isomorphisms** (from [GL26, Lemma 5.13],
`lem:zero_iff_pushforward_zero`): for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated
algebraic spaces and `P` a compact generator of `D_qc(Y)`, a morphism `g` of `D_qc(Y)` is invertible
if `Rf_*(g ⊗^L P)` is.  The cone of `g` is sent to the cone of `Rf_*(g ⊗^L P)`, which is zero, so it
is zero by Lemma 5.13. -/
theorem isIso_of_isIso_pushTensor {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom f)
    (P : (Dqc Y).FullSubcategory) (hP : IsCompactGeneratorQc (Y := Y) P)
    {A A' : (Dqc Y).FullSubcategory} (g : A ⟶ A')
    (h : IsIso ((tensorQcRight P ⋙ pushQc f hf.qc hf.qs).map g)) : IsIso g := by
  obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle g
  have hΦ := (tensorQcRight P ⋙ pushQc f hf.qc hf.qs).map_distinguished _ hT
  have h₀ : IsZero ((tensorQcRight P ⋙ pushQc f hf.qc hf.qs).obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ hΦ).2 h
  have hD : IsZero ((push f).obj (tensorObj Z.obj (qcObj P))) := (Dqc X).ι.map_isZero h₀
  have hZ₀ : IsZero Z := IsZero.of_full_of_faithful_of_isZero (Dqc Y).ι Z
    ((isZero_iff_isZero_push_tensorObj f hf P hP Z.obj
        Z.property).2 hD)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ₀

end Conservative

/-! ### The cone of `ν_E` -/

section Cone

/-- **`cone(ν_E) ⊗^L P ≅ cone(ν_{E ⊗^L P})`** ([GL26, proof of Proposition 5.16]) for `P ∈ D_qc(Y)`
perfect: if `Z` completes the canonical morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)` to a distinguished
triangle and `Z'` that of `E ⊗^L P`, then `Z ⊗^L P ≅ Z'`. -/
theorem nonempty_tensorQcRight_iso_of_distinguished {Y : AlgebraicSpaces B S hS}
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E A P : (Dqc Y).FullSubcategory) (hP : Perf Y P.obj) {Z Z' : (Dqc Y).FullSubcategory}
    {v : _ ⟶ Z} {w : Z ⟶ E⟦(1 : ℤ)⟧} {v' : _ ⟶ Z'} {w' : Z' ⟶ ((tensorQcRight P).obj E)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (qcReflexMap adjY E A) v w ∈ distTriang _)
    (hT' : Triangle.mk (qcReflexMap adjY ((tensorQcRight P).obj E) A) v' w' ∈
      distTriang _) :
    Nonempty ((tensorQcRight P).obj Z ≅ Z') := by
  obtain ⟨θ, hθ⟩ := exists_iso_tensorQcRight_map_qcReflexMap adjY E A P hP
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ ((tensorQcRight P).map_distinguished _ hT) hT'
    (Iso.refl _) θ (hθ.trans (Category.id_comp _).symm))⟩

end Cone

/-! ### `Rf_*(ν_M)` -/

section Push

/-- **`Rf_*(ν_M)` is an isomorphism when `Rf_*M` is perfect** ([GL26, proof of Proposition 5.16]).
With `ω = f^×𝒪_X`, followed by the isomorphisms

`Rf_*𝐑𝓗om(𝐑𝓗om(M, ω), ω) ≅ 𝐑𝓗om(Rf_*𝐑𝓗om(M, ω), 𝒪_X) ≅ 𝐑𝓗om(𝐑𝓗om(Rf_*M, 𝒪_X), 𝒪_X)`

of [GL26, Lemma 5.9] it is the canonical morphism of `Rf_*M` (`pushQc_map_qcReflexMapOfAdj`), which
is an isomorphism because `Rf_*M` is perfect (`isIso_qcReflexMapOfAdj_of_perf`).  The first
arguments of the internal Homs of `D_qc(X)` are perfect, so these are `𝐑𝓗om(K, -) = - ⊗^L K^∨`
(`tensorQcRightAdjOfPerf`). -/
theorem isIso_pushQc_map_bidualNu_of_perf
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (M : (Dqc Y).FullSubcategory) (hM : Perf X ((pushQc f hf.qc hf.qs).obj M).obj) :
    IsIso ((pushQc f hf.qc hf.qs).map (bidualNu f hf adjY M)) := by
  let adj₁ := tensorQcRightAdjOfPerf _ hM
  have h₂ : Perf X ((tensorQcRight (Mates.dualQc _ hM)).obj (structureQcObj X)).obj :=
    RingedSite.IsPerfect.of_iso _ (perf_dual hM) ((IntegralTransform.tensorLeftUnitor (X := X)).app
      _).symm
  let η := (pushQcQcHomUpperTimesIsoOfAdj f hf M (tensorQcRightQcHomAdj adjY M)
    adj₁).app (structureQcObj X)
  have h₃ : Perf X ((pushQc f hf.qc hf.qs).obj
      ((qcHom adjY M).obj ((upperTimes f hf).obj (structureQcObj X)))).obj :=
    RingedSite.IsPerfect.of_iso _ h₂ ((Dqc X).ι.mapIso η.symm)
  let adj₂ := tensorQcRightAdjOfPerf _ h₂
  let adj₃ := tensorQcRightAdjOfPerf _ h₃
  let e := (pushQcQcHomUpperTimesIsoOfAdj f hf _ (tensorQcRightQcHomAdj adjY _)
    adj₃).app (structureQcObj X) ≪≫
      (asIso (internalHomMap adj₂ adj₃ η.inv)).app (structureQcObj X)
  have := isIso_qcReflexMapOfAdj_of_perf hM adj₁ adj₂
  rw [← pushQc_map_qcReflexMapOfAdj f hf adjY M (structureQcObj X) adj₁ adj₂ adj₃] at this
  exact (isIso_comp_right_iff _ e.hom).1 this

end Push

/-! ### Proposition 5.16 -/

section Final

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
    (hf : IsQcqsHom f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj) :
    IsIso (bidualNu f hf adjY E) := by
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc Y hf.srcQc hf.srcQs
  have hperf : Perf Y (P : (Dqc Y).FullSubcategory).obj :=
    (isCompactAb_iff_perf hf.srcQc hf.srcQs P).1
      ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb (P : (Dqc Y).FullSubcategory)).1
        hP.isCompactObject)
  obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle (bidualNu f hf adjY E)
  obtain ⟨Z', v', w', hT'⟩ := distinguished_cocone_triangle
    (bidualNu f hf adjY ((tensorQcRight P).obj E))
  obtain ⟨e⟩ := nonempty_tensorQcRight_iso_of_distinguished adjY E (dualizingQc f hf) P hperf hT hT'
  have hν := isIso_pushQc_map_bidualNu_of_perf f hf adjY ((tensorQcRight P).obj E)
    (hE.perf_push_tensorObj hperf)
  have hZ' : IsZero ((pushQc f hf.qc hf.qs).obj Z') :=
    (Triangle.isZero₃_iff_isIso₁ _ ((pushQc f hf.qc hf.qs).map_distinguished _ hT')).2 hν
  have hZP : IsZero ((push f).obj (tensorObj Z.obj (qcObj P))) :=
    (Dqc X).ι.map_isZero (hZ'.of_iso ((pushQc f hf.qc hf.qs).mapIso e))
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (IsZero.of_full_of_faithful_of_isZero (Dqc Y).ι Z
    ((isZero_iff_isZero_push_tensorObj f hf P hP Z.obj Z.property).2 hZP))

end Final

end FourierMukai.RelativelyQuasiPerfect
