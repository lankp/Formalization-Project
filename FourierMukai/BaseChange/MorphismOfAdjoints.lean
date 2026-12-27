/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.BaseChange.Cube
public import FourierMukai.Mates.BaseChange
public import FourierMukai.Mates.MateRestrict
public import FourierMukai.Mates.MonoidalPseudofunctor
public import FourierMukai.Mates.TorIndependentOfFlat
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceComp

/-!
# GL26 Lemma 10.2 for algebraic spaces, on `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10,
**Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`): in Setup 2.20
(`setup:fm_cube_pullback`), for `K ∈ D_qc(Y₁ ×_S Y₂)`, the isomorphisms

* `α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` of Lemma 6.11
  (`lem:fm_cube_flat_base_change_natural_isomorphism`) and
* `β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` of Lemma 10.1
  (`lem:fm_cube_pullback_natural_isomorphism`)

are left and right mates under the square of categories `D_qc(Y₁)`, `D_qc(Y₂)`, `D_qc(Y₁ ×_S T)`,
`D_qc(Y₂ ×_S T)` with horizontal functors `Φ_K`, `Φ_{L(t')^*K}` and the adjunctions
`L t_i^* ⊣ R(t_i)_*`.

`FourierMukai/BaseChange/Cube.lean` has the 2-cells `α^K`, `β^K` (`FMCube.alpha`, `FMCube.beta` for
`tensorPullPushData B S hS`) as natural transformations of functors on `D(𝒪)`, their invertibility
at the objects of `D_qc` (`isIso_alpha_app_of_flatBaseChangeRightQc`,
`isIso_beta_app_of_projectionFormulaQc`) and
`BaseChange.mateEquiv_alpha_eq_beta_tensorPullPushData`: `β^K` is the right mate of `α^K` on `D(𝒪)`.
Here the statement is made **on `D_qc`**, as in [GL26].

## Main definitions

* `PhiQc`, `PhiTQc`: `Φ_K`, `Φ_{L(t')^*K}` as functors between the full subcategories `D_qc`;
  `pullQcP`, `pushQcP`, `adjQc`: `L t^*`, `R t_*` and `L t^* ⊣ R t_*` on `D_qc`.
* `alphaQc`, `betaQc`: `α^K`, `β^K` as natural transformations of functors between the `D_qc`
  (same components).
* `pullPushDataQc`, `pullQcMonoidal_δ_hom`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`), the adjoint
  pair of pseudofunctors, and the tensor structure map of `Lg^*` on `D_qc`.

## Main results

* **`mateEquiv_alphaQc_eq_betaQc`**: `β^K` is the right mate of `α^K` with respect to
  `L t₁^* ⊣ R(t₁)_*`, `L t₂^* ⊣ R(t₂)_*` on `D_qc` (no flatness needed).
* `isIso_alphaQc`, `isIso_betaQc`: they are isomorphisms (Lemmas 6.11 and 10.1).
* **`isIso_alphaQc_betaQc_and_mateEquiv_eq`**: both are isomorphisms and they are mates;
  `counitSquare_alphaQc_betaQc`, `unitSquare_alphaQc_betaQc`: the equivalent conditions (2), (3) of
  Lemma 7.4 (`lem:morph_adj`),
  (2) being the counit square.
* **`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat`**: the same with the hypotheses on the cube
  used for Lemmas 6.11 and 10.1.

## Implementation notes

### Proof

The abstract `FMCube.counitSquare_alpha_beta` is condition (2) of Lemma 7.4 on `D(𝒪)`, the pasting
of the six faces of the diagram; it gives the mate equation there
(`FMCube.mateEquiv_alpha_eq_beta`), and mates commute with restriction to full subcategories
(`Mates.mateEquiv_resTwoCell`).

* `PushQcqs C`: the four morphisms `f'₁`, `g'₁`, `t₁`, `t₂` of the cube along which `R(-)_*` is
  taken are quasi-compact and quasi-separated, so that `Φ_K`, `Φ_{L(t')^*K}`, `R(t_i)_*` preserve
  `D_qc` (Stacks 08FA (1)).  In Setup 2.20 all spaces are Noetherian and this holds
  (`pushQcqs_setupCube`).
* Invertibility: `isIso_alphaQc_betaQc_and_mateEquiv_eq` takes the hypotheses of
  `isIso_alpha_app_of_flatBaseChangeRightQc` and `isIso_beta_app_of_projectionFormulaQc` of
  `Cube.lean` (flat base change on `D_qc` for the two faces, projection formula on `D_qc` for `t'`).
  `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat` derives them from `f'₁`, `f'₂` flat and `t'`
  quasi-compact quasi-separated: `flatBaseChangeRightQc_of_isFlat`,
  AxiomMath's `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent` (Stacks 08IR) and
  `projectionFormulaQc_of` (Stacks 08IN).
* The functors on `D_qc` are restrictions (`ObjectProperty.lift`) of those of
  `tensorPullPushData B S hS`; `pullQcP f` and `pushQcP f hqc hqs` are `AlgebraicSpace.pullQc f` and
  `AlgebraicSpace.pushQc f hqc hqs` up to the spelling `(tensorPullPushData B S hS).pull f` of
  `AlgebraicSpace.pull f`.
* Mathlib conventions as in `FourierMukai/BaseChange/IntegralTransformCube.lean`.

The proofs use Stacks 08F4, 08F5 and 08FA (1); `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat`
also uses 0A1K/08IR, 0D6D, 08IN, that a flat
morphism is Tor independent of every morphism, and the symmetry of Tor independence
(AxiomMath's `TorIndependent.symm`).

### Non-vacuity

The identity cube on a quasi-compact quasi-separated algebraic space, at a zero kernel
(`pushQcqs_constFMCube`, `isIso_alphaQc_betaQc_and_mateEquiv_eq_id`).

## References

* [GL26] Lemmas 2.13 and 10.2, Setup 2.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F4, 08F5, 08FA, 08IN, 08IR, 0D6D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space FourierMukai.BaseChange.FMCube

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries

open FourierMukai.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D_qc` is preserved -/

section Preserve

/-- `Lf^*` preserves `D_qc` (Stacks 08F4), for the functor of `tensorPullPushData`. -/
lemma dqc_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ∀ E : (tensorPullPushData B S hS).obj Y, Dqc Y E →
      Dqc X (((tensorPullPushData B S hS).pull f).obj E) :=
  fun E hE ↦ AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f
    E hE

/-- `Rf_*` preserves `D_qc` for `f` quasi-compact and quasi-separated (Stacks 08FA (1)), for the
functor of `tensorPullPushData`. -/
lemma dqc_push {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) :
    ∀ E : (tensorPullPushData B S hS).obj X, Dqc X E →
      Dqc Y (((tensorPullPushData B S hS).push f).obj E) :=
  fun E hE ↦ AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f hqc hqs E hE

/-- The integral transform `Φ_K = R(p₂)_*(L(p₁)^*(-) ⊗^L K)` preserves `D_qc` for `K ∈ D_qc` and
`p₂` quasi-compact and quasi-separated (Stacks 08F4, 08F5, 08FA (1)). -/
lemma dqc_transform {X Y₁ Y₂ : AlgebraicSpaces B S hS} (p₁ : X ⟶ Y₁) (p₂ : X ⟶ Y₂)
    (hqc : IsQuasiCompact B S hS p₂.hom) (hqs : IsQuasiSeparated B S hS p₂.hom)
    {K : D B S hS X} (hK : Dqc X K) :
    ∀ E : (tensorPullPushData B S hS).obj Y₁, Dqc Y₁ E →
      Dqc Y₂ (((tensorPullPushData B S hS).transform p₁ p₂ K).obj E) :=
  fun E hE ↦ AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS p₂ hqc hqs _
    (AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X _ _
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS p₁ E hE)
    hK)

end Preserve

/-! ### The functors and 2-cells on `D_qc` -/

variable (C : FMCube (AlgebraicSpaces B S hS))

/-- The morphisms `f'₁`, `g'₁`, `t₁`, `t₂` of the cube, along which `R(-)_*` is taken in
Lemma 10.2, are quasi-compact and quasi-separated. -/
structure PushQcqs : Prop where
  qc_f'₁ : IsQuasiCompact B S hS C.f'₁.hom
  qs_f'₁ : IsQuasiSeparated B S hS C.f'₁.hom
  qc_g'₁ : IsQuasiCompact B S hS C.g'₁.hom
  qs_g'₁ : IsQuasiSeparated B S hS C.g'₁.hom
  qc_t₁ : IsQuasiCompact B S hS C.t₁.hom
  qs_t₁ : IsQuasiSeparated B S hS C.t₁.hom
  qc_t₂ : IsQuasiCompact B S hS C.t₂.hom
  qs_t₂ : IsQuasiSeparated B S hS C.t₂.hom

variable {C} (hC : PushQcqs C) {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K)

/-- `Lf^* : D_qc(Y) ⥤ D_qc(X)` (the restriction of `(tensorPullPushData B S hS).pull f`). -/
def pullQcP {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (Dqc Y).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  resFunctor ((tensorPullPushData B S hS).pull f) (dqc_pull f)

/-- The object of `D(𝒪_X)` underlying `Lf^*E`, for `E ∈ D_qc(Y)`, is the derived pullback of the
object underlying `E`. -/
@[simp] lemma pullQcP_obj_obj {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (E : (Dqc Y).FullSubcategory) :
    ((pullQcP f).obj E).obj = ((tensorPullPushData B S hS).pull f).obj E.obj := rfl

/-- The morphism of `D(𝒪_X)` underlying `Lf^*φ`, for a morphism `φ` of `D_qc(Y)`, is the derived
pullback of the morphism underlying `φ`. -/
@[simp] lemma pullQcP_map_hom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    {E F : (Dqc Y).FullSubcategory} (φ : E ⟶ F) :
    ((pullQcP f).map φ).hom = ((tensorPullPushData B S hS).pull f).map φ.hom := rfl

/-- `Rf_* : D_qc(X) ⥤ D_qc(Y)` for `f` quasi-compact and quasi-separated (the restriction of
`(tensorPullPushData B S hS).push f`). -/
def pushQcP {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) : (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  resFunctor ((tensorPullPushData B S hS).push f) (dqc_push f hqc hqs)

/-- For `f` quasi-compact and quasi-separated, the object of `D(𝒪_Y)` underlying `Rf_*E`, for
`E ∈ D_qc(X)`, is the derived pushforward of the object underlying `E`. -/
@[simp] lemma pushQcP_obj_obj {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hqc : IsQuasiCompact B S hS f.hom) (hqs : IsQuasiSeparated B S hS f.hom)
    (E : (Dqc X).FullSubcategory) :
    ((pushQcP f hqc hqs).obj E).obj = ((tensorPullPushData B S hS).push f).obj E.obj := rfl

/-- For `f` quasi-compact and quasi-separated, the morphism of `D(𝒪_Y)` underlying `Rf_*φ`, for a
morphism `φ` of `D_qc(X)`, is the derived pushforward of the morphism underlying `φ`. -/
@[simp] lemma pushQcP_map_hom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hqc : IsQuasiCompact B S hS f.hom) (hqs : IsQuasiSeparated B S hS f.hom)
    {E F : (Dqc X).FullSubcategory} (φ : E ⟶ F) :
    ((pushQcP f hqc hqs).map φ).hom = ((tensorPullPushData B S hS).push f).map φ.hom := rfl

/-- `Lf^* ⊣ Rf_*` on `D_qc`, with the unit and counit of the adjunction on `D(𝒪)`. -/
def adjQc {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) : pullQcP f ⊣ pushQcP f hqc hqs :=
  resAdj ((tensorPullPushData B S hS).adj f) (dqc_pull f) (dqc_push f hqc hqs)

/-- For `f` quasi-compact and quasi-separated, the unit `E ⟶ Rf_*Lf^*E` of the adjunction on `D_qc`
is, on underlying objects, the unit of `Lf^* ⊣ Rf_*` on `D(𝒪)`. -/
@[simp] lemma adjQc_unit_app_hom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hqc : IsQuasiCompact B S hS f.hom) (hqs : IsQuasiSeparated B S hS f.hom)
    (E : (Dqc Y).FullSubcategory) :
    ((adjQc f hqc hqs).unit.app E).hom =
      ((tensorPullPushData B S hS).adj f).unit.app E.obj := rfl

/-- For `f` quasi-compact and quasi-separated, the counit `Lf^*Rf_*E ⟶ E` of the adjunction on
`D_qc` is, on underlying objects, the counit of `Lf^* ⊣ Rf_*` on `D(𝒪)`. -/
@[simp] lemma adjQc_counit_app_hom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hqc : IsQuasiCompact B S hS f.hom) (hqs : IsQuasiSeparated B S hS f.hom)
    (E : (Dqc X).FullSubcategory) :
    ((adjQc f hqc hqs).counit.app E).hom =
      ((tensorPullPushData B S hS).adj f).counit.app E.obj := rfl

include hC hK in
/-- `Φ_K` preserves `D_qc` for `K ∈ D_qc(Y₁ ×_S Y₂)`. -/
lemma dqc_phi : ∀ E : (tensorPullPushData B S hS).obj C.Y₁, Dqc C.Y₁ E →
    Dqc C.Y₂ ((C.Φ (tensorPullPushData B S hS) K).obj E) :=
  dqc_transform C.f'₂ C.f'₁ hC.qc_f'₁ hC.qs_f'₁ hK

include hC hK in
/-- `Φ_{L(t')^*K}` preserves `D_qc` for `K ∈ D_qc(Y₁ ×_S Y₂)`. -/
lemma dqc_phiT : ∀ E : (tensorPullPushData B S hS).obj C.Y₁T, Dqc C.Y₁T E →
    Dqc C.Y₂T ((C.ΦT (tensorPullPushData B S hS) K).obj E) :=
  dqc_transform C.g'₂ C.g'₁ hC.qc_g'₁ hC.qs_g'₁
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS C.t' K hK)

/-- **`Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)`** (GL26 Setup 2.20), for `K ∈ D_qc(Y₁ ×_S Y₂)`: the restriction
of `FMCube.Φ`. -/
def PhiQc : (Dqc C.Y₁).FullSubcategory ⥤ (Dqc C.Y₂).FullSubcategory :=
  resFunctor (C.Φ (tensorPullPushData B S hS) K) (dqc_phi hC hK)

/-- Let `K` lie in `D_qc`, and let the direct images of the cube be taken along quasi-compact
quasi-separated morphisms. The object underlying `Φ_K(E)`, for `E ∈ D_qc(Y₁)`, is the integral
transform on `D(𝒪)` of the object underlying `E`. -/
@[simp] lemma phiQc_obj_obj (E : (Dqc C.Y₁).FullSubcategory) :
    ((PhiQc hC hK).obj E).obj = (C.Φ (tensorPullPushData B S hS) K).obj E.obj := rfl

/-- Let `K` lie in `D_qc`, and let the direct images of the cube be taken along quasi-compact
quasi-separated morphisms. The morphism underlying `Φ_K(φ)`, for a morphism `φ` of `D_qc(Y₁)`, is
the integral transform on `D(𝒪)` of the morphism underlying `φ`. -/
@[simp] lemma phiQc_map_hom {E F : (Dqc C.Y₁).FullSubcategory} (φ : E ⟶ F) :
    ((PhiQc hC hK).map φ).hom = (C.Φ (tensorPullPushData B S hS) K).map φ.hom := rfl

/-- **`Φ_{L(t')^*K} : D_qc(Y₁ ×_S T) ⥤ D_qc(Y₂ ×_S T)`** (GL26 Setup 2.20): the restriction of
`FMCube.ΦT`. -/
def PhiTQc : (Dqc C.Y₁T).FullSubcategory ⥤ (Dqc C.Y₂T).FullSubcategory :=
  resFunctor (C.ΦT (tensorPullPushData B S hS) K) (dqc_phiT hC hK)

/-- Let `K` lie in `D_qc`, and let the direct images of the cube be taken along quasi-compact
quasi-separated morphisms. The object underlying `Φ_{L(t')^*K}(E)`, for `E ∈ D_qc(Y₁ ×_S T)`, is the
integral transform on `D(𝒪)` of the object underlying `E`. -/
@[simp] lemma phiTQc_obj_obj (E : (Dqc C.Y₁T).FullSubcategory) :
    ((PhiTQc hC hK).obj E).obj = (C.ΦT (tensorPullPushData B S hS) K).obj E.obj := rfl

/-- Let `K` lie in `D_qc`, and let the direct images of the cube be taken along quasi-compact
quasi-separated morphisms. The morphism underlying `Φ_{L(t')^*K}(φ)`, for a morphism `φ` of
`D_qc(Y₁ ×_S T)`, is the integral transform on `D(𝒪)` of the morphism underlying `φ`. -/
@[simp] lemma phiTQc_map_hom {E F : (Dqc C.Y₁T).FullSubcategory} (φ : E ⟶ F) :
    ((PhiTQc hC hK).map φ).hom = (C.ΦT (tensorPullPushData B S hS) K).map φ.hom := rfl

/-- **`α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*`** of Lemma 6.11, as a natural transformation
of functors `D_qc(Y₁) ⥤ D_qc(Y₂ ×_S T)`: the restriction of `FMCube.alpha`. -/
def alphaQc :
    PhiQc hC hK ⋙ pullQcP C.t₂ ⟶ pullQcP C.t₁ ⋙ PhiTQc hC hK :=
  resTwoCell (C.alpha (tensorPullPushData B S hS) K) (dqc_phi hC hK) (dqc_pull C.t₂)
    (dqc_pull C.t₁) (dqc_phiT hC hK)

/-- `alphaQc` is the restriction of `FMCube.alpha`; `resTwoCell_app_hom` gives its components. -/
lemma alphaQc_eq_resTwoCell :
    alphaQc hC hK = resTwoCell (C.alpha (tensorPullPushData B S hS) K) (dqc_phi hC hK)
      (dqc_pull C.t₂) (dqc_pull C.t₁) (dqc_phiT hC hK) := rfl

/-- **`β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}`** of Lemma 10.1, as a natural
transformation of functors `D_qc(Y₁ ×_S T) ⥤ D_qc(Y₂)`: the restriction of `FMCube.beta`. -/
def betaQc :
    pushQcP C.t₁ hC.qc_t₁ hC.qs_t₁ ⋙ PhiQc hC hK ⟶
      PhiTQc hC hK ⋙ pushQcP C.t₂ hC.qc_t₂ hC.qs_t₂ :=
  resTwoCell (C.beta (tensorPullPushData B S hS) K) (dqc_push C.t₁ hC.qc_t₁ hC.qs_t₁)
    (dqc_phi hC hK) (dqc_phiT hC hK) (dqc_push C.t₂ hC.qc_t₂ hC.qs_t₂)

/-- `betaQc` is the restriction of `FMCube.beta`; `resTwoCell_app_hom` gives its components. -/
lemma betaQc_eq_resTwoCell :
    betaQc hC hK = resTwoCell (C.beta (tensorPullPushData B S hS) K)
      (dqc_push C.t₁ hC.qc_t₁ hC.qs_t₁) (dqc_phi hC hK) (dqc_phiT hC hK)
      (dqc_push C.t₂ hC.qc_t₂ hC.qs_t₂) := rfl

/-! ### Lemma 10.2 -/

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`), the mate equation on
`D_qc`: for a cube of algebraic spaces (Setup 2.20) and `K ∈ D_qc(Y₁ ×_S Y₂)`, the natural
transformation `β^K` of functors on `D_qc` is the right mate of `α^K` with respect to the
adjunctions `L t₁^* ⊣ R(t₁)_*` and `L t₂^* ⊣ R(t₂)_*` on `D_qc`.  No flatness is needed for the
equation. -/
@[paper GL26 "lem:integral_transform_is_morphism_of_adjoints"
  "cube hypotheses in place of Setup 2.20"]
theorem mateEquiv_alphaQc_eq_betaQc :
    mateEquiv (adjQc C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc C.t₂ hC.qc_t₂ hC.qs_t₂)
        (alphaQc hC hK) =
      betaQc hC hK :=
  (mateEquiv_resTwoCell ((tensorPullPushData B S hS).adj C.t₁)
    ((tensorPullPushData B S hS).adj C.t₂) (C.alpha (tensorPullPushData B S hS) K)
    (dqc_phi hC hK) (dqc_phiT hC hK) (dqc_pull C.t₁) (dqc_push C.t₁ hC.qc_t₁ hC.qs_t₁)
    (dqc_pull C.t₂) (dqc_push C.t₂ hC.qc_t₂ hC.qs_t₂)).trans
    (congrArg (fun b ↦ resTwoCell b (dqc_push C.t₁ hC.qc_t₁ hC.qs_t₁) (dqc_phi hC hK)
      (dqc_phiT hC hK) (dqc_push C.t₂ hC.qc_t₂ hC.qs_t₂))
        (C.mateEquiv_alpha_eq_beta (tensorPullPushData B S hS) K))

/-- **Lemma 6.11 on `D_qc`**: `α^K` is an isomorphism of functors `D_qc(Y₁) ⥤ D_qc(Y₂ ×_S T)`, under
the hypothesis of `isIso_alpha_app_of_flatBaseChangeRightQc` (flat base change on `D_qc` for the
face `Y₁₂T = Y₁₂ ×_{Y₂} Y₂T`). -/
theorem isIso_alphaQc (h : ∀ E : D B S hS C.Y₁₂, Dqc C.Y₁₂ E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₂).app E)) :
    IsIso (alphaQc hC hK) :=
  (isIso_resTwoCell_iff _ _ _ _ _).2 (isIso_alpha_app_of_flatBaseChangeRightQc C h hK)

/-- **Lemma 10.1 on `D_qc`**: `β^K` is an isomorphism of functors `D_qc(Y₁ ×_S T) ⥤ D_qc(Y₂)`,
under the hypotheses of `isIso_beta_app_of_projectionFormulaQc` (flat base change on `D_qc` for the
face
`Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`, projection formula on `D_qc` for `t'`). -/
theorem isIso_betaQc (h : ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E))
    (hp : ∀ K : D B S hS C.Y₁₂, Dqc C.Y₁₂ K → ∀ E : D B S hS C.Y₁₂T, Dqc C.Y₁₂T E →
      IsIso (((tensorPullPushData B S hS).projMap C.t' K).app E)) :
    IsIso (betaQc hC hK) :=
  (isIso_resTwoCell_iff _ _ _ _ _).2 (isIso_beta_app_of_projectionFormulaQc C h hp hK)

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) for algebraic spaces: in a
cube of algebraic spaces (Setup 2.20) in which `f'₁`, `g'₁`, `t₁`, `t₂` are quasi-compact and
quasi-separated, for `K ∈ D_qc(Y₁ ×_S Y₂)`, the natural transformations
`α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` (Lemma 6.11) and
`β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` (Lemma 10.1) of functors between the categories
`D_qc` are isomorphisms, and `β^K` is the right mate of `α^K` (so `α^K` is the left mate of
`β^K`) with respect to `L t₁^* ⊣ R(t₁)_*` and `L t₂^* ⊣ R(t₂)_*`.

Hypotheses `h₂`, `h₁`, `hp`: those of `isIso_alpha_app_of_flatBaseChangeRightQc` and
`isIso_beta_app_of_projectionFormulaQc` (flat base change on `D_qc` for the two faces of the cube,
projection formula on `D_qc` for `t'`); `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat` derives
them from AxiomMath's theorems. -/
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq (h₂ : ∀ E : D B S hS C.Y₁₂, Dqc C.Y₁₂ E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₂).app E))
    (h₁ : ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E))
    (hp : ∀ K : D B S hS C.Y₁₂, Dqc C.Y₁₂ K → ∀ E : D B S hS C.Y₁₂T, Dqc C.Y₁₂T E →
      IsIso (((tensorPullPushData B S hS).projMap C.t' K).app E)) :
    IsIso (alphaQc hC hK) ∧ IsIso (betaQc hC hK) ∧
      mateEquiv (adjQc C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc C.t₂ hC.qc_t₂ hC.qs_t₂)
        (alphaQc hC hK) = betaQc hC hK :=
  ⟨isIso_alphaQc hC hK h₂, isIso_betaQc hC hK h₁ hp,
    mateEquiv_alphaQc_eq_betaQc hC hK⟩

/-- **Lemma 10.2**, in the form of a morphism of adjoints (condition (2) of Lemma 7.4,
`lem:morph_adj`): the square
`Φ_{L(t')^*K}(ξ¹) ∘ α^K R(t₁)_* = ξ²Φ_{L(t')^*K} ∘ L t₂^*(β^K)` of natural transformations
`L t₂^* Φ_K R(t₁)_* ⟶ Φ_{L(t')^*K}` on `D_qc` commutes, `ξ^i` the counit of
`L t_i^* ⊣ R(t_i)_*`. -/
theorem counitSquare_alphaQc_betaQc :
    CounitSquare (adjQc C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc C.t₂ hC.qc_t₂ hC.qs_t₂)
      (alphaQc hC hK) (betaQc hC hK) :=
  ((mate_eq_tfae _ _ _ _).out 1 2).1 (mateEquiv_alphaQc_eq_betaQc hC hK)

/-- **Lemma 10.2**, condition (3) of Lemma 7.4 (`lem:morph_adj`): the unit square of `α^K` and
`β^K` on `D_qc` commutes.  This is **Remark 10.4**: with `ζ^i` the unit of
`L t_i^* ⊣ R(t_i)_*`, `(t₂)_*(α^K) ∘ ζ²_{Φ_K} = β^K_{t₁^*} ∘ Φ_K(ζ¹)` as natural transformations
`Φ_K ⟶ (t₂)_* Φ_{(t')^*K} t₁^*` (`UnitSquare`, condition (3) of Lemma 7.4).

Source statement: Assume the hypothesis of \Cref{lem:integral_transform_is_morphism_of_adjoints}.
Denote by $\zeta^i$ the unit of $t_i^\ast \dashv (t_i)_\ast$ if $i\in\{1,2\}$. From
\Cref{lem:morph_adj,lem:integral_transform_is_morphism_of_adjoints}, we have that the following
diagram is commutative: [the square with top $\zeta^2_{\Phi_K}\colon \Phi_K \to (t_2)_\ast
t_2^\ast \Phi_K$, left $\Phi_K(\zeta^1)\colon \Phi_K \to \Phi_K (t_1)_\ast t_1^\ast$, right
$(t_2)_\ast (\alpha^K)$ and bottom $\beta^K_{t_1^\ast}\colon \Phi_K (t_1)_\ast t_1^\ast \to
(t_2)_\ast \Phi_{(t^\prime)^\ast K}t_1^\ast$]. -/
@[paper GL26 "10.4"]
theorem unitSquare_alphaQc_betaQc :
    UnitSquare (adjQc C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc C.t₂ hC.qc_t₂ hC.qs_t₂)
      (alphaQc hC hK) (betaQc hC hK) :=
  ((mate_eq_tfae _ _ _ _).out 1 3).1 (mateEquiv_alphaQc_eq_betaQc hC hK)

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) for algebraic spaces, from
AxiomMath's theorems only: in a cube of algebraic spaces (Setup 2.20) with `f'₁`, `f'₂` flat and
`f'₁`, `g'₁`, `t₁`, `t₂`, `t'` quasi-compact and quasi-separated (the hypotheses on the cube used
for Lemmas 6.11 and 10.1, and those needed to restrict the functors to `D_qc`), for
`K ∈ D_qc(Y₁ ×_S Y₂)`, `α^K` and `β^K` are isomorphisms of functors between the categories `D_qc`
and are left and right mates under `L t₁^* ⊣ R(t₁)_*`, `L t₂^* ⊣ R(t₂)_*`.

The proof uses Stacks 08F4, 08F5, 08FA (1), 0A1K/08IR
(`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`,
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`), 0D6D
(`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`), "flat ⟹ Tor independent" and
its symmetry, 08IN. -/
@[paper GL26 "lem:integral_transform_is_morphism_of_adjoints"
  "cube hypotheses in place of Setup 2.20, with α^K and β^K invertible"]
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat
    (hfl₁ : IsFlat B S hS C.f'₁.hom) (hfl₂ : IsFlat B S hS C.f'₂.hom)
    (hqc : IsQuasiCompact B S hS C.t'.hom) (hqs : IsQuasiSeparated B S hS C.t'.hom) :
    IsIso (alphaQc hC hK) ∧ IsIso (betaQc hC hK) ∧
      mateEquiv (adjQc C.t₁ hC.qc_t₁ hC.qs_t₁) (adjQc C.t₂ hC.qc_t₂ hC.qs_t₂)
        (alphaQc hC hK) = betaQc hC hK :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq hC hK
    (flatBaseChangeRightQc_of_isFlat C hfl₁ hC.qc_f'₁ hC.qs_f'₁)
    (fun E hE ↦ (congrArg IsIso (theta_app_eq_baseChangeMap C.sq₁ C.isPullback₁.flip.w
      E)).mpr (isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _
        C.isPullback₁.flip hC.qc_t₁
        hC.qs_t₁ (Space.TorIndependent.symm B S hS
          (Space.torIndependent_of_isFlat_left C.f'₂ C.t₁ hfl₂)) E hE))
    (projectionFormulaQc_of C hqc hqs)

/-! ### Non-vacuity -/

section NonVacuity

variable (X : Sp B S hS)

/-- In the identity cube on a quasi-compact quasi-separated algebraic space, the morphisms along
which `R(-)_*` is taken (identities) are quasi-compact and quasi-separated. -/
theorem pushQcqs_constFMCube : PushQcqs (constFMCube (AlgebraicSpaces B S hS) X.obj) :=
  ⟨(isQcqsHom (𝟙 X)).qc, (isQcqsHom (𝟙 X)).qs, (isQcqsHom (𝟙 X)).qc, (isQcqsHom (𝟙 X)).qs,
    (isQcqsHom (𝟙 X)).qc, (isQcqsHom (𝟙 X)).qs, (isQcqsHom (𝟙 X)).qc, (isQcqsHom (𝟙 X)).qs⟩

/-- **Lemma 10.2 applies**: the identity cube on a quasi-compact quasi-separated algebraic space,
at a zero kernel; all hypotheses of `isIso_alphaQc_betaQc_and_mateEquiv_eq` hold
(`constFMCube_flatBaseChangeRightQc`,
`constFMCube_flatBaseChangeLeftQc`, `constFMCube_projectionFormulaQc`). -/
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_id :
    IsIso (alphaQc (pushQcqs_constFMCube X) (Dqc_of_isZero (isZero_zeroObj X.obj))) ∧
      IsIso (betaQc (pushQcqs_constFMCube X)
        (Dqc_of_isZero (isZero_zeroObj X.obj))) ∧
      mateEquiv (adjQc _ (pushQcqs_constFMCube X).qc_t₁ (pushQcqs_constFMCube X).qs_t₁)
          (adjQc _ (pushQcqs_constFMCube X).qc_t₂ (pushQcqs_constFMCube X).qs_t₂)
          (alphaQc (pushQcqs_constFMCube X) (Dqc_of_isZero (isZero_zeroObj X.obj))) =
        betaQc (pushQcqs_constFMCube X) (Dqc_of_isZero (isZero_zeroObj X.obj)) :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq (pushQcqs_constFMCube X) (Dqc_of_isZero
      (isZero_zeroObj X.obj))
    (constFMCube_flatBaseChangeRightQc X.obj) (constFMCube_flatBaseChangeLeftQc X.obj)
    (constFMCube_projectionFormulaQc X.obj)

end NonVacuity

end FourierMukai.BaseChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 2.13, monoidal part -/

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the adjoint pair of pseudofunctors: on the
category `Sp` of quasi-compact quasi-separated algebraic spaces, `X ↦ D_qc(X)` with `f ↦ Lf^*`,
`f ↦ Rf_*`, their composition isomorphisms, the adjunctions `Lf^* ⊣ Rf_*` and the conjugacy of the
composition isomorphisms form a `PullPushData` (`Mates.dqcPullPushData`, by Stacks 08F4 and
08FA).  It is an abbreviation: a second name of `Mates.dqcPullPushData`, for the statement of
Lemma 2.13.

Source statement: Let $\operatorname{Sp}$ be the category of quasi-compact quasi-separated algebraic
spaces over a base scheme (e.g.\ $\mathbb{Z}$). For each $X\in \operatorname{Sp}$, set $X^\ast =
X_\ast = D_{\operatorname{qc}}(X)$, which is a closed $\Delta$-category with product $\otimes$ and
internal Hom $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,-)$. For $g\colon W \to Y$ and
$f\colon Y \to X$ in $\operatorname{Sp}$, write $f^\ast := \mathbf{L}f^\ast\colon
D_{\operatorname{qc}}(X) \to D_{\operatorname{qc}}(Y)$ and $f_\ast := \mathbf{R}f_\ast\colon
D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(X)$, and $d_{f,g}$ and $c_{f,g}$ be respectively
as in \cite[\href{https://stacks.math.columbia.edu/tag/0D6D}{Tags 0D6D} and
\href{https://stacks.math.columbia.edu/tag/0D6E}{0D6E}]{StacksProject}. In the sense of
\cite[(3.6.10)]{Lipman:2009}, this defines an adjoint pair $({}^\ast,{}_\ast)$ of monoidal
$\Delta$-pseudofunctors on $\operatorname{Sp}$. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(adjoint pair of pseudofunctors)"]
abbrev pullPushDataQc :
    CategoricalPreliminaries.PullPushData (Sp B S hS) :=
  dqcPullPushData

section Monoidal

variable {X X' : AlgebraicSpaces B S hS}

/-- The tensor structure map of `Mates.pullQcMonoidal` is the isomorphism of Stacks
07A4. -/
theorem pullQcMonoidal_δ_hom (g : X' ⟶ X) (K L : (AlgebraicSpace.Dqc X).FullSubcategory) :
    (@Functor.OplaxMonoidal.δ _ _ (monoidalDqc X) _ _
        (monoidalDqc X') _
        (FourierMukai.Mates.pullQcMonoidal g).toOplaxMonoidal K L).hom =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (K.obj, L.obj) :=
  rfl

end Monoidal

end FourierMukai.BaseChange
