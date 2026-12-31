/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Characterizations
public import Preliminaries.Categories.ObjectProperty.FullSubcategory
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.CanonicalMorphism
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Involution

/-!
# The canonical morphism for the internal Hom of `D_qc`, and Lemma 2.11

GL26 states Proposition 5.16 (`prop:ballard_quasi_perfect_involution`) for the internal Hom
`𝐑𝓗om` of `D_qc(Y)` (bold in GL26) and Definition 8.1 for the derived sheaf Hom `ℝ𝓗om` of `D(Y)`
(blackboard).  The proof of Lemma 8.5 (`lem:involution_for_f_perfect`, second paragraph) passes
from one to the other by Lemma 2.11 (`lem:internal_hom`) and Stacks 0A8A.  This file does that step
for the canonical morphisms themselves.

The commutation `qcReflexMap_comp` shows that the canonical morphisms themselves correspond under
the isomorphism of Lemma 2.11.

## Main results

* `RelativelyQuasiPerfect.qcReflexMap adj E A : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)` in `D_qc(X)`, defined in
  `TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/PushforwardBiduality.lean`: the
  canonical morphism of GL26 (proof of
  Proposition 5.16) for `𝐑𝓗om = Q ∘ R𝓗om(i -, i -)` (`AlgebraicSpace.qcHom`, Lemma 2.11) and the
  adjunction `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` of `D_qc(X)` (`AlgebraicSpace.tensorQcRightQcHomAdj`): the
  transpose of the symmetry (`AlgebraicSpace.braidQc`) followed by the evaluation, as `reflexMap` on
  `D(X)`.  At `A = f^×𝒪_X` it is the morphism `ν` of Proposition 5.16,
  `RelativelyQuasiPerfect.bidualNu` (`bidualNu_eq_qcReflexMap`, by definition).
* `qcReflexMap_comp`: if `R𝓗om(E, A)` and `R𝓗om(i𝐑𝓗om(E, A), A)` have quasi-coherent cohomology,
  then `i(qcReflexMap) ≫ ψ = reflexMap E A` for the isomorphism
  `ψ : i𝐑𝓗om(𝐑𝓗om(E, A), A) ≅ R𝓗om(R𝓗om(E, A), A)` built from the counit of `i ⊣ Q` (Lemma 2.11).
* `isIso_qcReflexMap_iff`: under the same hypotheses, `qcReflexMap` is an isomorphism iff
  `reflexMap` is.

## Implementation notes

The proofs use AxiomMath's `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor` (Stacks
08F5), through `tensorQcRight`, and, for `bidualNu_eq_qcReflexMap`, the theorems through which `f^×`
is defined (`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`).

## References

* [GL26] Lemmas 2.11 and 8.5, Proposition 5.16, Definition 8.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0A8A.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.Reflexivity

open DCAG.AlgebraicSpace DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X : AlgebraicSpaces B S hS}
  {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)

/-- The morphism `ν` of Proposition 5.16 (`RelativelyQuasiPerfect.bidualNu`) is the canonical
morphism of `D_qc(Y)` at `A = f^×𝒪_X`. -/
theorem bidualNu_eq_qcReflexMap
    {X' : AlgebraicSpaces B S hS} (f : X ⟶ X')
    (hf : Duality.IsQcqsHom f) (E : (Dqc X).FullSubcategory) :
    RelativelyQuasiPerfect.bidualNu f hf adj E =
      qcReflexMap adj E (RelativelyQuasiPerfect.dualizingQc f hf) :=
  rfl

/-- The symmetry of `D_qc(X)` is that of `D(X)`. -/
theorem ι_map_braidQc_hom_app (M F : (Dqc X).FullSubcategory) :
    (Dqc X).ι.map ((AlgebraicSpace.braidQc M).hom.app F) = (braid M.obj F.obj).hom :=
  AlgebraicSpace.braidQc_hom_app_hom M F

/-- The transpose of `qcReflexMap`. -/
theorem homEquiv_symm_qcReflexMap (E A : (Dqc X).FullSubcategory) :
    ((tensorQcRightQcHomAdj adj ((qcHom adj E).obj A)).homEquiv E A).symm
        (qcReflexMap adj E A) =
      (AlgebraicSpace.braidQc E).hom.app _ ≫
        (tensorQcRightQcHomAdj adj E).counit.app A := by
  rw [qcReflexMap_eq, homEquiv_symm_qcReflexMapOfAdj]

/-- **The evaluation of `D_qc(X)` is the evaluation of `D(X)` after the counit of `i ⊣ Q`**:
`i(ev_qc) = (ε ⊗ E) ≫ ev`. -/
theorem ι_map_counit_tensorQcRightQcHomAdj (E A : (Dqc X).FullSubcategory) :
    (Dqc X).ι.map ((tensorQcRightQcHomAdj adj E).counit.app A) =
      ((tensor X).map (adj.counit.app (sheafHomObj E.obj A.obj))).app E.obj ≫
        evalMap E.obj A.obj := by
  have hE (F : (Dqc X).FullSubcategory) : Dqc X (((Dqc X).ι ⋙ (tensor X).flip.obj E.obj).obj F) :=
    qcohDerived_smallEtaleDerivedTensor X F.obj E.obj F.property E.property
  rw [tensorQcRightQcHomAdj_eq]
  refine (Adjunction.map_restrictFullyFaithful_counit_app (L := (Dqc X).lift _ hE)
    (adj.comp (tensorSheafHomAdj E.obj)) (Functor.FullyFaithful.id _)
    (ObjectProperty.fullyFaithfulι _)
    (Functor.leftUnitor _ ≪≫ ((Dqc X).liftCompιIso _ hE).symm) (Functor.rightUnitor _).symm
    A).trans ?_
  simp [evalMap_eq]

/-- **Transposes in `D_qc(X)` and in `D(X)`**: for `x : E ⟶ 𝐑𝓗om(P, Z)` in `D_qc(X)`, the
transpose of `x` under the adjunction of `D_qc(X)` is, after `i`, the transpose under the
adjunction of `D(X)` of `i x` followed by the counit of `i ⊣ Q`. -/
theorem ι_map_homEquiv_symm (P E Z : (Dqc X).FullSubcategory)
    (x : E ⟶ (qcHom adj P).obj Z) :
    (Dqc X).ι.map (((tensorQcRightQcHomAdj adj P).homEquiv E Z).symm x) =
      ((tensorSheafHomAdj P.obj).homEquiv E.obj Z.obj).symm
        ((Dqc X).ι.map x ≫ adj.counit.app (sheafHomObj P.obj Z.obj)) := by
  let y : E ⟶ Q.obj (sheafHomObj P.obj Z.obj) := x
  let ε : (Dqc X).ι.obj (Q.obj (sheafHomObj P.obj Z.obj)) ⟶ sheafHomObj P.obj Z.obj :=
    adj.counit.app (sheafHomObj P.obj Z.obj)
  have h : ((tensorSheafHomAdj P.obj).homEquiv E.obj Z.obj).symm ((Dqc X).ι.map y ≫ ε) =
      ((tensor X).map ((Dqc X).ι.map y)).app P.obj ≫ ((tensor X).map ε).app P.obj ≫
        evalMap P.obj Z.obj := by
    rw [homEquiv_symm_eq, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [Adjunction.homEquiv_counit, Functor.map_comp, ι_map_counit_tensorQcRightQcHomAdj]
  -- The two sides of the statement are morphisms between `i ((- ⊗ P) E)` and `E ⊗ P`, which agree
  -- by the definition of `tensorQcRight`.
  exact h.symm

/-- The transpose under the adjunction of `D(X)` of `i(qcReflexMap E A)` followed by the counit of
`i ⊣ Q` is the symmetry followed by `(ε ⊗ E) ≫ ev`. -/
theorem homEquiv_symm_ι_map_qcReflexMap (E A : (Dqc X).FullSubcategory) :
    ((tensorSheafHomAdj ((qcHom adj E).obj A).obj).homEquiv E.obj A.obj).symm
        ((Dqc X).ι.map (qcReflexMap adj E A) ≫
          adj.counit.app (sheafHomObj ((qcHom adj E).obj A).obj A.obj)) =
      (braid E.obj ((qcHom adj E).obj A).obj).hom ≫
        ((tensor X).map (adj.counit.app (sheafHomObj E.obj A.obj))).app E.obj ≫
          evalMap E.obj A.obj := by
  have h : (Dqc X).ι.map ((AlgebraicSpace.braidQc E).hom.app ((qcHom adj E).obj A) ≫
      (tensorQcRightQcHomAdj adj E).counit.app A) =
      (braid E.obj ((qcHom adj E).obj A).obj).hom ≫
        ((tensor X).map (adj.counit.app (sheafHomObj E.obj A.obj))).app E.obj ≫
          evalMap E.obj A.obj := by
    rw [Functor.map_comp]
    -- `i` of a tensor product of `D_qc(X)` is the tensor product of `D(X)` by definition.
    exact congrArg₂ (· ≫ ·) (ι_map_braidQc_hom_app E _)
      (ι_map_counit_tensorQcRightQcHomAdj adj E A)
  rw [← ι_map_homEquiv_symm, homEquiv_symm_qcReflexMap]
  exact h

/-- The isomorphism `ψ : i𝐑𝓗om(𝐑𝓗om(E, A), A) ≅ R𝓗om(R𝓗om(E, A), A)` of Lemma 2.11, when
`D = R𝓗om(E, A)` and `R𝓗om(i Q D, A)` have quasi-coherent cohomology: the counit of `i ⊣ Q` at
`R𝓗om(i Q D, A)`, then `R𝓗om(ε_D⁻¹, A)`. -/
def doubleDualQcIso (E A : (Dqc X).FullSubcategory)
    (hD : Dqc X (sheafHomObj E.obj A.obj))
    (hDD : Dqc X (sheafHomObj ((Dqc X).ι.obj ((qcHom adj E).obj A)) A.obj)) :
    (Dqc X).ι.obj ((qcHom adj ((qcHom adj E).obj A)).obj A) ≅
      sheafHomObj (sheafHomObj E.obj A.obj) A.obj :=
  @asIso _ _ _ _ (adj.counit.app _) (isIso_counit_app_of_mem adj hDD) ≪≫
    ((AlgebraicSpace.sheafHom X).mapIso (@asIso _ _ _ _ (adj.counit.app (sheafHomObj E.obj A.obj))
      (isIso_counit_app_of_mem adj hD)).symm.op).app A.obj

/-- Let `c : H ⟶ R𝓗om(E, A)` be an isomorphism of `D(X)` and `q : E ⟶ R𝓗om(H, A)` a morphism whose
transpose is the symmetry followed by `(c ⊗ E) ≫ ev`.  Then `q ≫ R𝓗om(c⁻¹, A)` is the canonical
morphism `E ⟶ R𝓗om(R𝓗om(E, A), A)`. -/
theorem comp_sheafHom_map_inv_eq_reflexMap {E A H : D B S hS X} (c : H ⟶ sheafHomObj E A) [IsIso c]
    (q : E ⟶ sheafHomObj H A)
    (hq : ((tensorSheafHomAdj H).homEquiv E A).symm q =
      (braid E H).hom ≫ ((tensor X).map c).app E ≫ evalMap E A) :
    q ≫ ((AlgebraicSpace.sheafHom X).map (inv c).op).app A = reflexMap E A := by
  have hc : ((tensor X).map (inv c)).app E ≫ ((tensor X).map c).app E = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  apply ((tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A).symm.injective
  rw [homEquiv_symm_comp_sheafHom_map, hq, map_comp_braid_hom_assoc, reassoc_of% hc,
    homEquiv_symm_reflexMap]

/-- **The canonical morphisms of `D_qc(X)` and of `D(X)` correspond under Lemma 2.11**: when
`R𝓗om(E, A)` and `R𝓗om(i𝐑𝓗om(E, A), A)` have quasi-coherent cohomology,
`i(qcReflexMap E A) ≫ ψ = reflexMap E A`. -/
theorem qcReflexMap_comp (E A : (Dqc X).FullSubcategory)
    (hD : Dqc X (sheafHomObj E.obj A.obj))
    (hDD : Dqc X (sheafHomObj ((Dqc X).ι.obj ((qcHom adj E).obj A)) A.obj)) :
    (Dqc X).ι.map (qcReflexMap adj E A) ≫ (doubleDualQcIso adj E A hD hDD).hom =
      reflexMap E.obj A.obj := by
  let c : ((qcHom adj E).obj A).obj ⟶ sheafHomObj E.obj A.obj :=
    adj.counit.app (sheafHomObj E.obj A.obj)
  have : IsIso c := isIso_counit_app_of_mem adj hD
  have h := comp_sheafHom_map_inv_eq_reflexMap c
    ((Dqc X).ι.map (qcReflexMap adj E A) ≫
      adj.counit.app (sheafHomObj ((qcHom adj E).obj A).obj A.obj))
    (homEquiv_symm_ι_map_qcReflexMap adj E A)
  -- `i 𝐑𝓗om(E, A)` is `i Q R𝓗om(E, A)` by the definition of `qcHom`.
  exact (Category.assoc _ _ _).symm.trans h

/-- **Lemma 2.11 for the canonical morphisms**: when `R𝓗om(E, A)` and `R𝓗om(i𝐑𝓗om(E, A), A)`
have quasi-coherent cohomology, the canonical morphism of `D_qc(X)` is an isomorphism iff the
canonical morphism of `D(X)` is. -/
theorem isIso_qcReflexMap_iff (E A : (Dqc X).FullSubcategory)
    (hD : Dqc X (sheafHomObj E.obj A.obj))
    (hDD : Dqc X (sheafHomObj ((Dqc X).ι.obj ((qcHom adj E).obj A)) A.obj)) :
    IsIso (qcReflexMap adj E A) ↔ IsIso (reflexMap E.obj A.obj) := by
  rw [← qcReflexMap_comp adj E A hD hDD]
  constructor
  · intro h
    infer_instance
  · intro h
    have : IsIso ((Dqc X).ι.map (qcReflexMap adj E A)) :=
      IsIso.of_isIso_comp_right _ (doubleDualQcIso adj E A hD hDD).hom
    exact isIso_of_fully_faithful (Dqc X).ι _

end DCAG.Reflexivity
