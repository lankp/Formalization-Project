/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.TensorHom
public import FourierMukai.BaseChange.ProjectionFormula
public import FourierMukai.Mates.DualPullback
public import FourierMukai.RelativelyQuasiPerfect.PushforwardInternalHom
public import FourierMukai.RelativelyQuasiPerfect.TensorComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso

/-!
# GL26 Proposition 5.12 for perfect `B`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`), **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`): for a morphism
`f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect,
there is an isomorphism, for all `G, B ∈ D_qc(X)`,

`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))`.

The proof has two parts: (I) the canonical morphism is an isomorphism for `B` perfect (for
every `E ∈ D_qc(Y)`); (II) for `E` `f`-quasi-perfect both sides commute with coproducts in `B`,
so the `B` for which it is an isomorphism form a localizing subcategory containing the compact
generators.  **This file is part (I)**; part (II) is not in this file.

## Main definitions

* `tensorComparisonQc … E G B : 𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))`, **the canonical
  morphism**, a morphism of `D_qc(Y)`: `TensorComparison.lean`'s `tensorComparison` for the
  symmetric monoidal categories `D_qc(X)`, `D_qc(Y)` (`Mates.monoidalDqc`, `symmetricDqc`), the
  symmetric monoidal functor `Lf^*` (`Mates.pullQcBraided`), the adjunctions `Lf^* ⊣ Rf_*`
  (`RelativelyQuasiPerfect.pullQcPushQcAdj`), `Rf_* ⊣ f^×` (`Duality.upperTimesAdj`) and
  `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` (`tensorQcRightQcHomAdj`).  It is defined for all `G`, `B`: the
  projection maps are invertible on `D_qc` by Stacks 08IN (`isIso_projectionMapRight`).
* `tensorComparisonQcNatTrans`: it is natural in `B`, a morphism of functors
  `D_qc(X) ⥤ D_qc(Y)`; `tensorComparisonQc_naturality_left`: it is natural in `G`.

## Main results

For `f : Y ⟶ X` satisfying the hypotheses of Stacks 0E55 (`IsQcqsHom`: `Y` quasi-compact and
quasi-separated, `X` quasi-separated, `f` quasi-compact and quasi-separated), a coherator
`adjY : i ⊣ Q` of `Y` (so that `𝐑𝓗om(E, -) = qcHom adjY E`, GL26 Lemma 2.11), `E ∈ D_qc(Y)` and
`G, B ∈ D_qc(X)`:

* **`isIso_tensorComparisonQc_of_perf`: for `B` perfect, the canonical morphism is an isomorphism**
  (`tensorComparisonQcIsoOfPerf`: the isomorphism).  For every `A ∈ D_qc(Y)`, composition with the
  canonical morphism is the bijection
  `Hom(A, 𝐑𝓗om(E, f^×G) ⊗^L Lf^*B) ≃ Hom(A, 𝐑𝓗om(E, f^×(G ⊗^L B)))` composed of
  `M ⊗^L Lf^*B ≅ 𝐑𝓗om((Lf^*B)^∨, M)` (Stacks 08JJ, from the duality `Mates.exactPairingDqc`),
  tensor/hom for `(Lf^*B)^∨` and for `E`, `Rf_* ⊣ f^×`, the isomorphism `(Lf^*B)^∨ ≅ Lf^*(B^∨)` of
  Lemma 2.16 (`Mates.pullDualQcIso`), the projection formula, tensor/hom for `B^∨`,
  `𝐑𝓗om(B^∨, G) ≅ G ⊗^L B` (Stacks 08JJ), `Rf_* ⊣ f^×` and tensor/hom for `E`
  (`tensorComparisonHomEquiv`, `isIso_tensorComparison`).

## Implementation notes

### Formal statements

* The hypothesis "`E` is `f`-quasi-perfect" is not used in part (I), and is not assumed.
* `X` is quasi-separated, not necessarily quasi-compact (`IsQcqsHom`).
* The canonical morphism is written as a composite of the canonical maps of the two adjunctions
  `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` and `Rf_* ⊣ f^×`; `homEquiv_symm_tensorComparison`
  (`TensorComparison.lean`, which applies as stated since `tensorComparisonQc` is `tensorComparison`
  for these adjunctions) identifies its adjoint for `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))`
  (`pushTensorQcHomAdj`, the composite adjunction) with GL26's composite of the inverse of the
  projection formula and the counit tensored with `B`.  GL26 writes `E` on the left
  (`Rf_*(E ⊗^L -)`); here it is on the right, as in the adjunction of Lemma 5.11.
* The morphism is natural in `B` (`tensorComparisonQcNatTrans`) and in `G`
  (`tensorComparisonQc_naturality_left`).

The proofs use AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`,
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding` (07A4 with the constraints of
0FPT), `AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect` (0E4Q (1)),
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`.

### Non-vacuity

`FourierMukaiExamples/RelativelyQuasiPerfect/UpperShriekPullback.lean`.

## References

* [GL26] Proposition 5.12, Lemma 2.11.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08IN, 08JJ, 0E55.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace

open FourierMukai.BaseChange FourierMukai.Duality FourierMukai.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- The adjunction `Lf^* ⊣ Rf_*` on `D_qc` (`pullQcPushQcAdj`) has the Hom-set bijections of the
adjunction on `D(𝒪)`. -/
theorem pullQcPushQcAdj_homEquiv_hom (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (A : (Dqc X).FullSubcategory)
    (M : (Dqc Y).FullSubcategory) (φ : (pullQc f).obj A ⟶ M) :
    ((pullQcPushQcAdj f hfqc hfqs).homEquiv A M φ).hom =
      (pullPushAdj f).homEquiv A.obj M.obj φ.hom := by
  have h := Adjunction.restrictFullyFaithful_homEquiv_apply (pullPushAdj f)
    (Dqc X).fullyFaithfulι (Dqc Y).fullyFaithfulι
    (ObjectProperty.liftCompιIso _ _ fun E ↦
      AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E.obj
      E.property).symm
    (ObjectProperty.liftCompιIso _ _ fun E ↦
      AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E.obj
      E.property).symm φ
  refine (congrArg (fun ψ : A ⟶ (pushQc f hfqc hfqs).obj M ↦ ψ.hom) h).trans ?_
  refine Eq.trans ?_ (Adjunction.homEquiv_unit (pullPushAdj f) _ _ _).symm
  change (pullPushAdj f).unit.app A.obj ≫ (push f).map (𝟙 _) ≫ (push f).map φ.hom ≫ 𝟙 _ = _
  exact congrArg (fun ψ ↦ (pullPushAdj f).unit.app A.obj ≫ ψ)
    ((congrArg (fun ψ ↦ ψ ≫ (push f).map φ.hom ≫ 𝟙 _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _)))

/-- The counit of `Lf^* ⊣ Rf_*` on `D_qc` (`pullQcPushQcAdj`) is the counit on `D(𝒪)`. -/
theorem pullQcPushQcAdj_counit_app_hom (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (M : (Dqc Y).FullSubcategory) :
    ((pullQcPushQcAdj f hfqc hfqs).counit.app M).hom =
      (pullPushAdj f).counit.app M.obj := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (pullPushAdj f)
    (Dqc X).fullyFaithfulι (Dqc Y).fullyFaithfulι
    (ObjectProperty.liftCompιIso _ _ fun E ↦
      AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E.obj
      E.property).symm
    (ObjectProperty.liftCompιIso _ _ fun E ↦
      AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E.obj
      E.property).symm M
  refine h.trans ?_
  simp [ObjectProperty.liftCompιIso]

/-- On `D_qc`, the projection map with the pulled back factor on the right
(`projectionMapRight`, for the monoidal functor `Lf^*` and the adjunction `Lf^* ⊣ Rf_*`) is the
projection map `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` of Stacks 08IN
(AxiomMath's `smallEtaleProjectionFormulaMap`). -/
theorem projectionMapRight_hom (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (E : (Dqc Y).FullSubcategory)
    (K : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    letI := monoidalDqc Y
    letI := (symmetricDqc X).toBraidedCategory
    letI := (symmetricDqc Y).toBraidedCategory
    letI := pullQcBraided f
    (projectionMapRight (pullQcPushQcAdj f hfqc hfqs) E K).hom =
      smallEtaleProjectionFormulaMap B S hS f E.obj K.obj := by
  let _ := monoidalDqc X
  let _ := monoidalDqc Y
  let _ := (symmetricDqc X).toBraidedCategory
  let _ := (symmetricDqc Y).toBraidedCategory
  let _ := pullQcBraided f
  refine (pullQcPushQcAdj_homEquiv_hom f hfqc hfqs _ _ _).trans ?_
  rw [BaseChange.smallEtaleProjectionFormulaMap_eq_homEquiv]
  congr 1
  refine Eq.trans (b := (smallEtaleDerivedPullbackTensorIso f).hom.app
      ((push f).obj E.obj, K.obj) ≫ ((AlgebraicSpace.tensor Y).map
        ((pullQcPushQcAdj f hfqc hfqs).counit.app E).hom).app ((pull f).obj K.obj))
    rfl ?_
  rw [pullQcPushQcAdj_counit_app_hom, Functor.uncurry_obj_map]
  refine congrArg (fun φ ↦ (smallEtaleDerivedPullbackTensorIso f).hom.app
    ((push f).obj E.obj, K.obj) ≫ φ) ?_
  exact ((congrArg (fun ψ ↦ ((AlgebraicSpace.tensor Y).map ((pullPushAdj f).counit.app E.obj)).app
    ((pull f).obj K.obj) ≫ ψ) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _)).symm

/-- **Stacks 08IN on `D_qc`**, in the form of `projectionMapRight`: for `f` quasi-compact and
quasi-separated, the projection maps `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` of the monoidal functor
`Lf^* : D_qc(X) ⥤ D_qc(Y)` are invertible. -/
theorem isIso_projectionMapRight (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (E : (Dqc Y).FullSubcategory)
    (K : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    letI := monoidalDqc Y
    letI := (symmetricDqc X).toBraidedCategory
    letI := (symmetricDqc Y).toBraidedCategory
    letI := pullQcBraided f
    IsIso (projectionMapRight (pullQcPushQcAdj f hfqc hfqs) E K) := by
  have h := isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs E.obj E.property K.obj
    K.property
  rw [← projectionMapRight_hom f hfqc hfqs E K] at h
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ (ObjectProperty.fullyFaithfulι (Dqc X))
    _ _ _ h

/-- **The canonical morphism of Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`):
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` in `D_qc(Y)`, for `f : Y ⟶ X` satisfying the
hypotheses of Stacks 0E55, a coherator `adjY` of `Y`, `E ∈ D_qc(Y)` and `G, B ∈ D_qc(X)`.  It is
`tensorComparison` (`TensorComparison.lean`) for the symmetric monoidal functor `Lf^*` and the
adjunctions `Lf^* ⊣ Rf_* ⊣ f^×` and `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` on `D_qc`: the symmetry of `⊗^L`, the
tensor–Hom diagonal `Lf^*B ⊗^L 𝐑𝓗om(E, f^×G) ⟶ 𝐑𝓗om(E, Lf^*B ⊗^L f^×G)`, and `𝐑𝓗om(E, -)` of the
comparison `Lf^*B ⊗^L f^×G ⟶ f^×(B ⊗^L G)` (the adjoint of the inverse of the projection formula,
Stacks 08IN, followed by the counit of `Rf_* ⊣ f^×`) and of the symmetry. -/
def tensorComparisonQc (hf : IsQcqsHom f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (G₀ K : (Dqc X).FullSubcategory) :
    (tensorQc ((qcHom adjY E).obj ((upperTimes f hf).obj G₀))).obj
        ((pullQc f).obj K) ⟶
      (qcHom adjY E).obj ((upperTimes f hf).obj ((tensorQc G₀).obj K)) :=
  letI := monoidalDqc X
  letI := monoidalDqc Y
  letI := (symmetricDqc X).toBraidedCategory
  letI := (symmetricDqc Y).toBraidedCategory
  letI := pullQcBraided f
  haveI : ∀ (E : (Dqc Y).FullSubcategory) (K : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (pullQcPushQcAdj f hf.qc hf.qs) E K) :=
    isIso_projectionMapRight f hf.qc hf.qs
  tensorComparison (pullQcPushQcAdj f hf.qc hf.qs) (upperTimesAdj f hf)
    (tensorQcRightQcHomAdj adjY E) G₀ K

/-- The canonical morphism of Proposition 5.12 as a morphism of functors of `B`:
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*(-) ⟶ 𝐑𝓗om(E, f^×(G ⊗^L -))`, functors `D_qc(X) ⥤ D_qc(Y)`. -/
def tensorComparisonQcNatTrans (hf : IsQcqsHom f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (G₀ : (Dqc X).FullSubcategory) :
    pullQc f ⋙
        tensorQc ((qcHom adjY E).obj ((upperTimes f hf).obj G₀)) ⟶
      tensorQc G₀ ⋙ upperTimes f hf ⋙ qcHom adjY E :=
  letI := monoidalDqc X
  letI := monoidalDqc Y
  letI := (symmetricDqc X).toBraidedCategory
  letI := (symmetricDqc Y).toBraidedCategory
  letI := pullQcBraided f
  haveI : ∀ (E : (Dqc Y).FullSubcategory) (K : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (pullQcPushQcAdj f hf.qc hf.qs) E K) :=
    isIso_projectionMapRight f hf.qc hf.qs
  tensorComparisonNatTrans (pullQcPushQcAdj f hf.qc hf.qs)
    (upperTimesAdj f hf) (tensorQcRightQcHomAdj adjY E) G₀

/-- The components of `tensorComparisonQcNatTrans` are the morphisms `tensorComparisonQc`. -/
theorem tensorComparisonQcNatTrans_app (hf : IsQcqsHom f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (G₀ K : (Dqc X).FullSubcategory) :
    (tensorComparisonQcNatTrans f hf adjY E G₀).app K =
      tensorComparisonQc f hf adjY E G₀ K :=
  rfl

/-- **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), naturality in `G`:
for `g : G ⟶ G'` in `D_qc(X)`, `𝐑𝓗om(E, f^×g) ⊗^L Lf^*B` followed by the canonical morphism at `G'`
is the canonical morphism at `G` followed by `𝐑𝓗om(E, f^×(g ⊗^L B))`
(`tensorComparison_naturality_left`).

The source statement is quoted at `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect`. -/
@[paper GL26
  "prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor"
  "(naturality in G)"]
theorem tensorComparisonQc_naturality_left (hf : IsQcqsHom f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) {G₀ G₀' : (Dqc X).FullSubcategory} (g : G₀ ⟶ G₀')
    (K : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    letI := monoidalDqc Y
    (qcHom adjY E).map ((upperTimes f hf).map g) ▷ (pullQc f).obj K ≫
        tensorComparisonQc f hf adjY E G₀' K =
      tensorComparisonQc f hf adjY E G₀ K ≫
        (qcHom adjY E).map ((upperTimes f hf).map (g ▷ K)) :=
  letI := monoidalDqc X
  letI := monoidalDqc Y
  letI := (symmetricDqc X).toBraidedCategory
  letI := (symmetricDqc Y).toBraidedCategory
  letI := pullQcBraided f
  haveI : ∀ (E : (Dqc Y).FullSubcategory) (K : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (pullQcPushQcAdj f hf.qc hf.qs) E K) :=
    isIso_projectionMapRight f hf.qc hf.qs
  tensorComparison_naturality_left (pullQcPushQcAdj f hf.qc hf.qs)
    (upperTimesAdj f hf) (tensorQcRightQcHomAdj adjY E) g K

/-- **Proposition 5.12 for perfect `B`**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`, part (I) of its
proof).  Let `f : Y ⟶ X` be a morphism of algebraic spaces satisfying the hypotheses of
Stacks 0E55 (`IsQcqsHom`; in particular a morphism of quasi-compact quasi-separated algebraic
spaces), `adjY` a coherator of `Y`, `E ∈ D_qc(Y)` and `G, B ∈ D_qc(X)` with `B` perfect.  Then the
canonical morphism `𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` is an isomorphism.  It holds
for every `E ∈ D_qc(Y)`, not only for `E` `f`-quasi-perfect. -/
theorem isIso_tensorComparisonQc_of_perf (hf : IsQcqsHom f) {Q : D B S hS Y ⥤ (Dqc
    Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (G₀ K : (Dqc X).FullSubcategory)
    (hK : Perf X K.obj) :
    IsIso (tensorComparisonQc f hf adjY E G₀ K) := by
  let _ := monoidalDqc X
  let _ := monoidalDqc Y
  let _ := (symmetricDqc X).toBraidedCategory
  let _ := (symmetricDqc Y).toBraidedCategory
  let _ := pullQcBraided f
  have : ∀ (E : (Dqc Y).FullSubcategory) (K : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (pullQcPushQcAdj f hf.qc hf.qs) E K) :=
    isIso_projectionMapRight f hf.qc hf.qs
  have hfK : Perf Y ((pullQc f).obj K).obj :=
    AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback f K.obj hK
  let _ := symmetricDqc Y
  let _ := exactPairingDqc K hK
  let _ := exactPairingDqc ((pullQc f).obj K) hfK
  -- `𝐑𝓗om(B^∨, -) = - ⊗^L B^∨∨` on `D_qc(X)`, `B^∨` being perfect
  have hK' : Perf X (dualQc K hK).obj := perf_dual hK
  let _ := exactPairingDqc (dualQc K hK) hK'
  exact isIso_tensorComparison (pullQcPushQcAdj f hf.qc hf.qs)
    (upperTimesAdj f hf) (tensorQcRightQcHomAdj adjY E) G₀ K
    (dualQc K hK) (dualQc ((pullQc f).obj K) hfK) (pullDualQcIso f K hK hfK)
    (tensorQcRightQcHomAdj adjY _) (tensorRightAdjunction (dualQc K hK) (dualQc _ hK'))
    (pullDualQcIso_evaluation f K hK hfK)

/-- **Proposition 5.12 for perfect `B`**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), as an isomorphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ≅ 𝐑𝓗om(E, f^×(G ⊗^L B))` of `D_qc(Y)` (`isIso_tensorComparisonQc_of_perf`).
-/
def tensorComparisonQcIsoOfPerf (hf : IsQcqsHom f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (G₀ K : (Dqc X).FullSubcategory)
    (hK : Perf X K.obj) :
    (tensorQc ((qcHom adjY E).obj ((upperTimes f hf).obj G₀))).obj
        ((pullQc f).obj K) ≅
      (qcHom adjY E).obj ((upperTimes f hf).obj ((tensorQc G₀).obj K)) :=
  @asIso _ _ _ _ (tensorComparisonQc f hf adjY E G₀ K)
    (isIso_tensorComparisonQc_of_perf f hf adjY
        E G₀ K hK)

end FourierMukai.RelativelyQuasiPerfect
