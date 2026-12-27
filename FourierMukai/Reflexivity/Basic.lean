/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.Characterizations
public import FourierMukai.AlgebraicSpace.InternalHom.TensorHom
public import FourierMukai.Reflexivity.Defs
public import FourierMukai.Tags.Attribute

/-!
# GL26 Definition 8.1 (`def:homologically_reflexive`): derived reflexivity

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §8
(`sec:derived_reflexive`), over an algebraic space `X`:

* **the canonical morphism** `E ⟶ R𝓗om(R𝓗om(E, A), A)` of GL26's Remark after Definition 8.1
  (`reflexMap`): the morphism corresponding to the identity of `R𝓗om(E, A)` under

  `Hom(R𝓗om(E, A), R𝓗om(E, A)) ≅ Hom(R𝓗om(E, A) ⊗^L E, A) ≅ Hom(E ⊗^L R𝓗om(E, A), A)
    ≅ Hom(E, R𝓗om(R𝓗om(E, A), A))`,

  i.e. the transpose, under `- ⊗^L R𝓗om(E, A) ⊣ R𝓗om(R𝓗om(E, A), -)` (Stacks 08J8), of the
  symmetry `E ⊗^L R𝓗om(E, A) ≅ R𝓗om(E, A) ⊗^L E` (Stacks 0FPT, `tensorBraiding`) followed by the
  evaluation `R𝓗om(E, A) ⊗^L E ⟶ A` (the counit of `- ⊗^L E ⊣ R𝓗om(E, -)`, `evalMap`);
* **Definition 8.1** (`IsDerivedReflexive`): `E` is *derived `A`-reflexive* if the canonical
  morphism is an isomorphism and `E`, `R𝓗om(E, A)` are bounded pseudo-coherent complexes;
* **the change of `A`**: an isomorphism `A ≅ A'` induces an isomorphism
  `R𝓗om(R𝓗om(E, A), A) ≅ R𝓗om(R𝓗om(E, A'), A')` (`doubleDualIsoOfIso`), compatible with the
  canonical morphisms (`reflexMap_comp_doubleDualIsoOfIso`), so derived `A`-reflexive objects are
  derived `A'`-reflexive (`IsDerivedReflexive.of_iso`).

## Main definitions

* `FourierMukai.Reflexivity.doubleDualIsoOfIso`: the isomorphism `R𝓗om(R𝓗om(E, A), A) ≅
  R𝓗om(R𝓗om(E, A'), A')` induced by `α : A ≅ A'` (GL26, proof of Lemma 8.3, last claim):
  `R𝓗om(R𝓗om(E, α)⁻¹, A)` followed by `R𝓗om(R𝓗om(E, A'), α)`.

## Main results

* `FourierMukai.Reflexivity.homEquiv_symm_comp_sheafHom_map`: Stacks 08J8, dinaturality in the
  internal-Hom variable (AxiomMath's
  `smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural`, in this library's names):
  for `φ : P' ⟶ P`, the transpose of `ψ ≫ R𝓗om(φ, C)` is `A ⊗ φ` followed by the transpose of `ψ`.
* `FourierMukai.Reflexivity.map_sheafHom_map_comp_evalMap`: naturality of the evaluation in its
  second variable: `(R𝓗om(E, β) ⊗ E) ≫ ev = ev ≫ β`.
* `FourierMukai.Reflexivity.reflexMap_eq_homEquiv`: Remark 8.2: the canonical morphism `E ⟶
  R𝓗om(R𝓗om(E, A), A)` is the image of the identity of `R𝓗om(E, A)` under the bijections
  `Hom(R𝓗om(E, A), R𝓗om(E, A)) ≅ Hom(R𝓗om(E, A) ⊗^L E, A) ≅ Hom(E ⊗^L R𝓗om(E, A), A) ≅ Hom(E,
  R𝓗om(R𝓗om(E, A), A))` given by the adjunctions `- ⊗^L E ⊣ R𝓗om(E, -)` and `- ⊗^L R𝓗om(E, A) ⊣
  R𝓗om(R𝓗om(E, A), -)` and the symmetry of `⊗^L`.
* `FourierMukai.Reflexivity.homEquiv_symm_reflexMap`: the transpose of the canonical morphism is
  the symmetry followed by the evaluation.
* `FourierMukai.Reflexivity.IsBoundedPseudoCoherent.of_iso`: bounded pseudo-coherence is invariant
  under isomorphism.
* `FourierMukai.Reflexivity.IsDerivedReflexive.of_iso`: for `α : A ≅ A'`, a derived `A`-reflexive
  `E` is derived `A'`-reflexive: the induced isomorphism of double duals is compatible with the
  canonical morphisms.
* `FourierMukai.Reflexivity.IsDerivedReflexive.nonempty_iso`: Lemma 8.3, (1) ⇒ (2)
  (`lem:derived_reflexive_by_covers`): a derived `A`-reflexive `E` admits an isomorphism `E ≅
  R𝓗om(R𝓗om(E, A), A)` (the canonical one).

## Implementation notes

### Formal statements

* `R𝓗om` is the derived sheaf Hom of `D(X)` (GL26's blackboard `ℝ𝓗om`,
  `AlgebraicSpace.sheafHomObj`), as in GL26's definition; `⊗^L` is `AlgebraicSpace.tensorObj`.
* "Bounded pseudo-coherent complex" (`IsBoundedPseudoCoherent`): pseudo-coherent (Stacks 08FT,
  `AlgebraicSpace.IsPseudoCoherent`) with cohomology sheaves vanishing outside a bounded range
  (AxiomMath's `DerivedCategoryB.IsBounded`).
* Avramov–Iyengar–Lipman, *Reflexivity and rigidity for complexes, II*, Definition 1.3.1 is the
  model; nothing of it is used.

## References

* [AIL11] Definition 1.3.1.
* [GL26] Remark 8.2, Definition 8.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08FT, 08J8, 0FPT.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.Reflexivity

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X : AlgebraicSpaces B S hS}

/-- The evaluation is the counit of `- ⊗^L E ⊣ R𝓗om(E, -)`. -/
theorem evalMap_eq (E A : D B S hS X) : evalMap E A = (tensorSheafHomAdj E).counit.app A :=
  rfl

/-- The transpose of `f : P ⟶ R𝓗om(E, C)` is `f ⊗ E` followed by the evaluation. -/
theorem homEquiv_symm_eq {E P C : D B S hS X} (f : P ⟶ sheafHomObj E C) :
    ((tensorSheafHomAdj E).homEquiv P C).symm f = ((tensor X).map f).app E ≫ evalMap E C := by
  rw [evalMap_eq]
  exact Adjunction.homEquiv_counit _ _ _ _

/-- The canonical morphism is the transpose of the symmetry followed by the evaluation. -/
theorem reflexMap_eq (E A : D B S hS X) :
    reflexMap E A = (tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A
      ((braid E (sheafHomObj E A)).hom ≫ evalMap E A) :=
  rfl

/-- `E` is bounded pseudo-coherent if and only if it is bounded and pseudo-coherent. -/
theorem isBoundedPseudoCoherent_iff {E : D B S hS X} :
    IsBoundedPseudoCoherent E ↔
      DerivedCategoryB.IsBounded E ∧ AlgebraicSpace.IsPseudoCoherent X E :=
  Iff.rfl

/-- A bounded pseudo-coherent complex is bounded. -/
theorem IsBoundedPseudoCoherent.isBounded {E : D B S hS X} (h : IsBoundedPseudoCoherent E) :
    DerivedCategoryB.IsBounded E :=
  (isBoundedPseudoCoherent_iff.1 h).1

/-- A bounded pseudo-coherent complex is pseudo-coherent. -/
theorem IsBoundedPseudoCoherent.isPseudoCoherent {E : D B S hS X}
    (h : IsBoundedPseudoCoherent E) : AlgebraicSpace.IsPseudoCoherent X E :=
  (isBoundedPseudoCoherent_iff.1 h).2

/-- The transpose of the canonical morphism of `D_qc(X)` is the symmetry followed by the
evaluation. -/
theorem homEquiv_symm_qcReflexMapOfAdj {E : (Dqc X).FullSubcategory}
    {H H' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj₁ : tensorQcRight E ⊣ H)
    (A : (Dqc X).FullSubcategory) (adj₂ : tensorQcRight (H.obj A) ⊣ H') :
    (adj₂.homEquiv E A).symm (qcReflexMapOfAdj adj₁ A adj₂) =
      (AlgebraicSpace.braidQc E).hom.app _ ≫ adj₁.counit.app A :=
  Equiv.symm_apply_apply _ _

/-! ### The canonical morphism -/

/-- **Stacks 08J8, dinaturality in the internal-Hom variable** (AxiomMath's
`smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural`, in this library's names): for
`φ : P' ⟶ P`, the transpose of `ψ ≫ R𝓗om(φ, C)` is `A ⊗ φ` followed by the transpose of `ψ`. -/
theorem homEquiv_symm_comp_sheafHom_map {A C P P' : D B S hS X} (φ : P' ⟶ P)
    (ψ : A ⟶ sheafHomObj P C) :
    ((tensorSheafHomAdj P').homEquiv A C).symm (ψ ≫ ((AlgebraicSpace.sheafHom X).map φ.op).app C) =
      ((tensor X).obj A).map φ ≫ ((tensorSheafHomAdj P).homEquiv A C).symm ψ := by
  rw [tensorSheafHomAdj_eq, tensorSheafHomAdj_eq]
  exact smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural B S hS X A C φ ψ

/-- Naturality of the evaluation in its second variable:
`(R𝓗om(E, β) ⊗ E) ≫ ev = ev ≫ β`. -/
@[reassoc]
theorem map_sheafHom_map_comp_evalMap (E : D B S hS X) {A A' : D B S hS X} (β : A ⟶ A') :
    ((tensor X).map (((AlgebraicSpace.sheafHom X).obj (op E)).map β)).app E ≫ evalMap E A' =
      evalMap E A ≫ β := by
  rw [evalMap_eq, evalMap_eq]
  exact (tensorSheafHomAdj E).counit_naturality β

/-- Naturality of the symmetry in its second variable:
`(E ⊗ φ) ≫ braid(E, P') = braid(E, P) ≫ (φ ⊗ E)`. -/
@[reassoc]
theorem map_comp_braid_hom (E : D B S hS X) {P P' : D B S hS X} (φ : P ⟶ P') :
    ((tensor X).obj E).map φ ≫ (braid E P').hom = (braid E P).hom ≫ ((tensor X).map φ).app E :=
  ((tensorBraiding X).hom.app E).naturality φ

/-- **Remark 8.2**: the canonical morphism `E ⟶ R𝓗om(R𝓗om(E, A), A)` is the image of the identity
of `R𝓗om(E, A)` under the bijections
`Hom(R𝓗om(E, A), R𝓗om(E, A)) ≅ Hom(R𝓗om(E, A) ⊗^L E, A) ≅ Hom(E ⊗^L R𝓗om(E, A), A)
≅ Hom(E, R𝓗om(R𝓗om(E, A), A))` given by the adjunctions `- ⊗^L E ⊣ R𝓗om(E, -)` and
`- ⊗^L R𝓗om(E, A) ⊣ R𝓗om(R𝓗om(E, A), -)` and the symmetry of `⊗^L`.  The comparison with
[AIL11, Definition 1.3.1] is bibliographic.

Source statement: \Cref{def:homologically_reflexive} is an analog of
\cite[Definition 1.3.1]{Avramov/Iyengar/Lipman:2011}. For convenience, we recall that the canonical
morphism is obtained via the following sequence of adjunctions:
$\operatorname{Hom}(\mathbb{R}\mathcal{H}om(E, A), \mathbb{R}\mathcal{H}om(E, A)) \cong
\operatorname{Hom}(\mathbb{R}\mathcal{H}om(E, A) \otimes^{\mathbf{L}} E, A) \cong
\operatorname{Hom}(E \otimes^{\mathbf{L}} \mathbb{R}\mathcal{H}om(E, A), A) \cong
\operatorname{Hom}(E, \mathbb{R}\mathcal{H}om(\mathbb{R}\mathcal{H}om(E, A), A))$. Take the morphism
obtained from the identity of $\mathbb{R}\mathcal{H}om(E, A)$. -/
@[paper GL26 "8.2"]
theorem reflexMap_eq_homEquiv (E A : D B S hS X) :
    reflexMap E A = (tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A
      ((braid E (sheafHomObj E A)).hom ≫
        ((tensorSheafHomAdj E).homEquiv (sheafHomObj E A) A).symm (𝟙 _)) := by
  simp only [reflexMap_eq, evalMap_eq, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- The transpose of the canonical morphism is the symmetry followed by the evaluation. -/
theorem homEquiv_symm_reflexMap (E A : D B S hS X) :
    ((tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A).symm (reflexMap E A) =
      (braid E (sheafHomObj E A)).hom ≫ evalMap E A := by
  rw [reflexMap_eq, Equiv.symm_apply_apply]

/-! ### Definition 8.1 -/

/-- Bounded pseudo-coherence is invariant under isomorphism. -/
theorem IsBoundedPseudoCoherent.of_iso {E F : D B S hS X} (e : E ≅ F)
    (h : IsBoundedPseudoCoherent E) : IsBoundedPseudoCoherent F := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hpc⟩ := isBoundedPseudoCoherent_iff.1 h
  exact isBoundedPseudoCoherent_iff.2
    ⟨⟨⟨a, fun i hi ↦ (ha i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)⟩,
    ⟨b, fun i hi ↦ (hb i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)⟩⟩,
    isPseudoCoherent_of_iso e hpc⟩

/-! ### Changing `A` along an isomorphism -/

/-- The isomorphism `R𝓗om(R𝓗om(E, A), A) ≅ R𝓗om(R𝓗om(E, A'), A')` induced by `α : A ≅ A'`
(GL26, proof of Lemma 8.3, last claim): `R𝓗om(R𝓗om(E, α)⁻¹, A)` followed by
`R𝓗om(R𝓗om(E, A'), α)`. -/
def doubleDualIsoOfIso (E : D B S hS X) {A A' : D B S hS X} (α : A ≅ A') :
    sheafHomObj (sheafHomObj E A) A ≅ sheafHomObj (sheafHomObj E A') A' :=
  ((AlgebraicSpace.sheafHom X).mapIso (((AlgebraicSpace.sheafHom X).obj (op E)).mapIso
    α.symm).op).app A ≪≫
    ((AlgebraicSpace.sheafHom X).obj (op (sheafHomObj E A'))).mapIso α

/-- **The canonical morphism commutes with a change of `A` along an isomorphism**: for
`α : A ≅ A'`, the canonical morphism for `A` followed by `doubleDualIsoOfIso E α` is the
canonical morphism for `A'`.  Proof on transposes: dinaturality of Stacks 08J8 in the internal-Hom
variable (AxiomMath's `smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural`),
naturality of the symmetry, and naturality of the evaluation. -/
theorem reflexMap_comp_doubleDualIsoOfIso (E : D B S hS X) {A A' : D B S hS X} (α : A ≅ A') :
    reflexMap E A ≫ (doubleDualIsoOfIso E α).hom = reflexMap E A' := by
  apply ((tensorSheafHomAdj (sheafHomObj E A')).homEquiv E A').symm.injective
  simp only [doubleDualIsoOfIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.op_hom,
    Iso.symm_hom]
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_comp_sheafHom_map, homEquiv_symm_reflexMap]
  rw [map_comp_braid_hom_assoc, Category.assoc, Category.assoc, map_sheafHom_map_comp_evalMap_assoc,
    Iso.inv_hom_id, Category.comp_id, homEquiv_symm_reflexMap]

/-- For `α : A ≅ A'`, a derived `A`-reflexive `E` is derived `A'`-reflexive: the induced isomorphism
of double duals is compatible with the canonical morphisms.  No finiteness of `A` is assumed. -/
theorem IsDerivedReflexive.of_iso {E A A' : D B S hS X} (h : IsDerivedReflexive E A) (α : A ≅ A') :
    IsDerivedReflexive E A' := by
  have := h.isIso_reflexMap
  refine ⟨?_, h.boundedPseudoCoherent,
    h.boundedPseudoCoherent_sheafHom.of_iso (((AlgebraicSpace.sheafHom X).obj (op E)).mapIso α)⟩
  rw [← reflexMap_comp_doubleDualIsoOfIso E α]
  infer_instance

/-! ### Lemma 8.3, (1) ⇒ (2) -/

/-- **Lemma 8.3, (1) ⇒ (2)** (`lem:derived_reflexive_by_covers`): a derived `A`-reflexive `E`
admits an isomorphism `E ≅ R𝓗om(R𝓗om(E, A), A)` (the canonical one). -/
theorem IsDerivedReflexive.nonempty_iso {E A : D B S hS X} (h : IsDerivedReflexive E A) :
    Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A) :=
  have := h.isIso_reflexMap
  ⟨asIso (reflexMap E A)⟩

end FourierMukai.Reflexivity
