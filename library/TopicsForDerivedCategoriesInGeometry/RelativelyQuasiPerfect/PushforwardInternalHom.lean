/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.ProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import TopicsForDerivedCategoriesInGeometry.Duality.Basic

/-!
# GL26 Lemma 5.9 (`lem:neeman23lem5_3`): `Rf_* 𝐑𝓗om(E, f^× P) ≅ 𝐑𝓗om(Rf_* E, P)`

Guisado Villalgordo–Lank (GL26), §5 (`sec:quasi-perfect`), **Lemma 5.9** (`lem:neeman23lem5_3`):
let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces.  For
`E ∈ D_qc(Y)` and `P ∈ D_qc(X)` there is an isomorphism

`Rf_* 𝐑𝓗om(E, f^× P) ≅ 𝐑𝓗om(Rf_* E, P)`,

with `𝐑𝓗om` the internal Hom of `D_qc` (bold in GL26;
`AlgebraicSpace/DerivedCategoriesOfSpaces/InternalHom/Basic.lean`, `qcHom`), `f^×` the right adjoint
of `Rf_* :
D_qc(Y) ⥤ D_qc(X)` (`library/TopicsForDerivedCategoriesInGeometry/Duality/Basic.lean`,
`upperTimes`).

## Main definitions

* `pushQcQcHomUpperTimesIsoOfAdj`: the isomorphism of Lemma 5.9, natural in `P`, for *any* right
  adjoints `R_E` of `- ⊗^L E` on `D_qc(Y)` and `R_{Rf_*E}` of `- ⊗^L Rf_*E` on `D_qc(X)` (GL26
  defines `𝐑𝓗om(E, -)` as such a right adjoint); `pushQcQcHomUpperTimesIso` is the case `𝐑𝓗om = Q ∘
  R𝓗om(i -, i -)` of Lemma 2.11 for any coherators `Q` of `X` and `Y` (which exist for qcqs spaces,
  `coheratorAdj`).
* `pushQcQcHomUpperTimesIsoApp`: the isomorphism of Lemma 5.9 (`lem:neeman23lem5_3`) at one object
  `P` of `D_qc(X)`.

## Implementation notes

The isomorphism is natural in `P`: it is one of functors `D_qc(X) ⥤ D_qc(X)`.

### Formal statements

* The hypothesis on `f` is `IsQcqsHom f` (`Y` quasi-compact and quasi-separated, `X`
  quasi-separated, `f` quasi-compact and quasi-separated), the hypotheses of Stacks 0E55 under
  which `f^×` is defined.  It holds for `X` and `Y` qcqs, as printed; quasi-compactness of `X` is
  used only to construct the coherator of `X`, which is here an argument.

The proofs use AxiomMath's
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`.

## References

* [GL26] Lemma 5.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A6, 08F4, 08FA, 08IN, 0E55.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace

open DCAG.BaseChange DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `Lf^* ⊣ Rf_*` on `D_qc` -/

section PullPush

/-- **`Lf^* ⊣ Rf_*` on `D_qc`** (Stacks 07A6, restricted to the full subcategories along
Stacks 08F4 and 08FA; Mathlib's `Adjunction.restrictFullyFaithful`). -/
def pullQcPushQcAdj {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    pullQc f ⊣ pushQc f hfqc hfqs :=
  (pullPushAdj f).restrictFullyFaithful (Dqc X).fullyFaithfulι (Dqc Y).fullyFaithfulι
    (ObjectProperty.liftCompιIso _ _ _).symm (ObjectProperty.liftCompιIso _ _ _).symm

/-- `pullQcPushQcAdj` is the restriction of `Lf^* ⊣ Rf_*` to the full subcategories `D_qc`. -/
theorem pullQcPushQcAdj_eq {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    pullQcPushQcAdj f hfqc hfqs =
      (pullPushAdj f).restrictFullyFaithful (Dqc X).fullyFaithfulι (Dqc Y).fullyFaithfulι
        (ObjectProperty.liftCompιIso _ _ _).symm (ObjectProperty.liftCompιIso _ _ _).symm :=
  rfl

end PullPush

/-! ### The projection formula as an isomorphism of functors -/

section Projection

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- **The projection formula, natural in `A`**: `A ⊗^L Rf_*E ⟶ Rf_*(Lf^*A ⊗^L E)`, the symmetry
of `⊗^L` followed by the projection map and by `Rf_*` of the symmetry. -/
def projNatTrans (E : D B S hS Y) :
    (tensor X).flip.obj ((push f).obj E) ⟶ pull f ⋙ (tensor Y).flip.obj E ⋙ push f where
  app A := ((tensorBraiding X).hom.app A).app ((push f).obj E) ≫
    smallEtaleProjectionFormulaMap B S hS f E A ≫
    (push f).map (((tensorBraiding Y).hom.app E).app ((pull f).obj A))
  naturality {A A'} a := by
    have h₁ := congrArg (fun φ ↦ φ.app ((push f).obj E)) ((tensorBraiding X).hom.naturality a)
    have h₂ := ((tensorBraiding Y).hom.app E).naturality ((pull f).map a)
    simp only [NatTrans.comp_app, Functor.flip_map_app, Functor.flip_obj_map] at h₁ h₂
    simp only [Functor.flip_obj_obj, Functor.comp_obj, Functor.flip_obj_map, Functor.comp_map,
      Category.assoc]
    rw [reassoc_of% h₁,
      reassoc_of% (BaseChange.smallEtaleProjectionFormulaMap_naturality_right f E a),
      ← Functor.map_comp, ← Functor.map_comp, h₂]

/-- The components of `projNatTrans` at objects of `D_qc(X)` are invertible, for `E ∈ D_qc(Y)`
(Stacks 08IN, `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`). -/
theorem isIso_projNatTrans_app (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) {E : D B S hS Y} (hE : Dqc Y E) {A : D B S hS X}
    (hA : Dqc X A) : IsIso ((projNatTrans f E).app A) := by
  have := isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs E hE A hA
  dsimp only [projNatTrans]
  infer_instance

/-- **The projection formula on `D_qc`, natural in `A`**: `A ⊗^L Rf_*E ≅ Rf_*(Lf^*A ⊗^L E)` for
`E ∈ D_qc(Y)`, as an isomorphism of functors `D_qc(X) ⥤ D_qc(X)` (Stacks 08IN). -/
def projIsoQc (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : (Dqc Y).FullSubcategory) :
    tensorQcRight ((pushQc f hfqc hfqs).obj E) ≅
      pullQc f ⋙ tensorQcRight E ⋙ pushQc f hfqc hfqs :=
  NatIso.ofComponents
    (fun A ↦ ObjectProperty.isoMk _
      (@asIso _ _ _ _ ((projNatTrans f E.obj).app A.obj)
        (isIso_projNatTrans_app f hfqc hfqs E.property A.property)))
    (fun {_ _} a ↦ ObjectProperty.hom_ext _ ((projNatTrans f E.obj).naturality a.hom))

/-- The components of `projIsoQc` are those of the projection formula, conjugated by the symmetry
of the tensor product. -/
theorem projIsoQc_hom_app_hom (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (E : (Dqc Y).FullSubcategory)
    (A : (Dqc X).FullSubcategory) :
    ((projIsoQc f hfqc hfqs E).hom.app A).hom =
      ((tensorBraiding X).hom.app A.obj).app ((push f).obj E.obj) ≫
        smallEtaleProjectionFormulaMap B S hS f E.obj A.obj ≫
          (push f).map (((tensorBraiding Y).hom.app E.obj).app ((pull f).obj A.obj)) := rfl

end Projection

/-! ### Lemma 5.9 -/

/-- **Lemma 5.9** (`lem:neeman23lem5_3`), for any internal Homs.  Let `f : Y ⟶ X` satisfy the
hypotheses of Stacks 0E55 (`IsQcqsHom`), `E ∈ D_qc(Y)`, and let `R_E` be a right adjoint of
`- ⊗^L E` on `D_qc(Y)` and `R_{Rf_*E}` one of `- ⊗^L Rf_*E` on `D_qc(X)` (GL26's `𝐑𝓗om(E, -)` and
`𝐑𝓗om(Rf_*E, -)`).  Then, naturally in `P ∈ D_qc(X)`,

`Rf_* R_E(f^× P) ≅ R_{Rf_*E}(P)`. -/
def pushQcQcHomUpperTimesIsoOfAdj {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (E : (Dqc Y).FullSubcategory)
    {RE : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ RE)
    {RF : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjF : tensorQcRight ((pushQc f hf.qc hf.qs).obj E) ⊣ RF) :
    upperTimes f hf ⋙ RE ⋙ pushQc f hf.qc hf.qs ≅ RF :=
  conjugateIsoEquiv
    ((pullQcPushQcAdj f hf.qc hf.qs).comp
      (adjE.comp (upperTimesAdj f hf)))
    adjF (projIsoQc f hf.qc hf.qs E)

/-- `pushQcQcHomUpperTimesIsoOfAdj` is the conjugate of the projection formula. -/
theorem pushQcQcHomUpperTimesIsoOfAdj_hom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (E : (Dqc Y).FullSubcategory)
    {RE : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ RE)
    {RF : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjF : tensorQcRight ((pushQc f hf.qc hf.qs).obj E) ⊣ RF) :
    (pushQcQcHomUpperTimesIsoOfAdj f hf E adjE adjF).hom =
      conjugateEquiv ((pullQcPushQcAdj f hf.qc hf.qs).comp (adjE.comp (upperTimesAdj f hf))) adjF
        (projIsoQc f hf.qc hf.qs E).hom :=
  rfl

/-- **Lemma 5.9** (`lem:neeman23lem5_3`).  Let `f : Y ⟶ X` satisfy the hypotheses of Stacks 0E55
(`IsQcqsHom`; e.g. `f` a morphism of qcqs algebraic spaces), `adjX : i ⊣ Q_X`, `adjY : i ⊣ Q_Y`
coherators of `X` and `Y` (they exist for qcqs spaces, `coheratorAdj`), and `E ∈ D_qc(Y)`.  With
`𝐑𝓗om = Q ∘ R𝓗om(i -, i -)` (Lemma 2.11, `qcHom`), there is an isomorphism, natural in
`P ∈ D_qc(X)`,

`Rf_* 𝐑𝓗om(E, f^× P) ≅ 𝐑𝓗om(Rf_* E, P)`. -/
@[paper GL26 "lem:neeman23lem5_3" "natural in P"]
def pushQcQcHomUpperTimesIso {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (E : (Dqc Y).FullSubcategory) :
    upperTimes f hf ⋙ qcHom adjY E ⋙ pushQc f hf.qc hf.qs ≅
      qcHom adjX ((pushQc f hf.qc hf.qs).obj E) :=
  pushQcQcHomUpperTimesIsoOfAdj f hf E (tensorQcRightQcHomAdj
      adjY E)
    (tensorQcRightQcHomAdj adjX _)

/-- **Lemma 5.9** (`lem:neeman23lem5_3`) at one object `P ∈ D_qc(X)`:
`Rf_* 𝐑𝓗om(E, f^× P) ≅ 𝐑𝓗om(Rf_* E, P)`.

Source statement: Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. For any $E\in D_{\operatorname{qc}}(Y)$ and $P\in D_{\operatorname{qc}}(X)$, there exists an
isomorphism \begin{displaymath} \mathbf{R}f_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}
(E ,f^\times P) \cong \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}( \mathbf{R}f_\ast E, P).
\end{displaymath} -/
@[paper GL26 "lem:neeman23lem5_3"]
def pushQcQcHomUpperTimesIsoApp {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (E : (Dqc Y).FullSubcategory) (P : (Dqc X).FullSubcategory) :
    (pushQc f hf.qc hf.qs).obj ((qcHom adjY E).obj ((upperTimes f hf).obj P)) ≅
      (qcHom adjX ((pushQc f hf.qc hf.qs).obj E)).obj P :=
  (pushQcQcHomUpperTimesIso f hf adjX adjY E).app P

end DCAG.RelativelyQuasiPerfect
