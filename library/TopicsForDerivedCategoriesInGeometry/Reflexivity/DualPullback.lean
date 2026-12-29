/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartwiseBaseChangeSheafHomPseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Pullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BraidedPull
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Dualizable
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.CanonicalMorphism
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Pullback

/-!
# Pullback of the dual of a perfect complex

For a morphism `f : Y ⟶ X` of algebraic spaces and `E` perfect on `X`, the canonical morphism
`Lf^*R𝓗om(E, 𝒪_X) ⟶ R𝓗om(Lf^*E, Lf^*𝒪_X)` of [GL26, Lemma 2.16] and the isomorphism
`Lf^*𝒪_X ≅ 𝒪_Y` give an isomorphism `Lf^*(E^∨) ≅ (Lf^*E)^∨` in `D_qc(Y)`.  It is compatible with the
evaluations `E^∨ ⊗^L E ⟶ 𝒪_X` and `(Lf^*E)^∨ ⊗^L Lf^*E ⟶ 𝒪_Y`.

## Main definitions

* `pullDualHom`: the canonical morphism `Lf^*(E^∨) ⟶ (Lf^*E)^∨` of `D(𝒪_Y)`, for every `E`.
* `pullDualQcIso`: for `E ∈ D_qc(X)` perfect, the isomorphism `Lf^*(E^∨) ≅ (Lf^*E)^∨` of `D_qc(Y)`.

## Main results

* `pullDualHom_evaluation`, `pullDualQcIso_evaluation`: the compatibility with the evaluations.
* `exactPairingDqc_evaluation_hom`: the evaluation of `exactPairingDqc` is the counit of
  `- ⊗^L E ⊣ R𝓗om(E, -)` at `𝒪_X`.

## Implementation notes

The canonical morphism is defined as an adjunct, and
`AlgebraicGeometry.Space.homEquiv_symm_smallEtaleDerivedPullbackSheafHomMap` (AxiomMath, Stacks
08JF) is its defining property; the compatibility with the evaluations is this property at `𝒪_X`.
The canonical morphism is invertible for `E` perfect by
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect` (AxiomMath,
Stacks 08I3).

## References

* [GL26], Lemma 2.16
* [Stacks Project, Tag 0FPU](https://stacks.math.columbia.edu/tag/0FPU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal

namespace DCAG.Mates

open DCAG.AlgebraicSpace

open DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] SmallEtale.instHasSheafify
  SmallEtale.instWEqualsLocallyBijective
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- **The canonical morphism `Lf^*(E^∨) ⟶ (Lf^*E)^∨`** of `D(𝒪_Y)`, for `f : Y ⟶ X` and
`E ∈ D(𝒪_X)`: the canonical morphism `Lf^*R𝓗om(E, 𝒪_X) ⟶ R𝓗om(Lf^*E, Lf^*𝒪_X)` of
[GL26, Lemma 2.16] followed by `R𝓗om(Lf^*E, -)` of `Lf^*𝒪_X ⟶ 𝒪_Y`. -/
def pullDualHom (f : Y ⟶ X) (E : D B S hS X) :
    (pull f).obj (dual E) ⟶ dual ((pull f).obj E) :=
  letI := monoidalD X
  letI := monoidalD Y
  letI := pullMonoidal f
  sheafHomPullbackMap f E (structureObj X) ≫
    ((AlgebraicSpace.sheafHom Y).obj (op ((pull f).obj E))).map (η (pull f))

/-- The canonical morphism `Lf^*(E^∨) ⟶ (Lf^*E)^∨` is compatible with the evaluations: tensored
with `Lf^*E` and followed by the evaluation of `Lf^*E`, it is
`Lf^*(E^∨) ⊗^L Lf^*E ≅ Lf^*(E^∨ ⊗^L E) ⟶ Lf^*𝒪_X ≅ 𝒪_Y`, the pullback of the evaluation of `E`. -/
theorem pullDualHom_evaluation (f : Y ⟶ X) (E : D B S hS X) :
    letI := monoidalD X
    letI := monoidalD Y
    letI := pullMonoidal f
    pullDualHom f E ▷ (pull f).obj E ≫ (tensorSheafHomAdj ((pull f).obj E)).counit.app (𝟙_ _) =
      μ (pull f) (dual E) E ≫ (pull f).map ((tensorSheafHomAdj E).counit.app (𝟙_ _)) ≫
        η (pull f) := by
  let _ := monoidalD X
  let _ := monoidalD Y
  let _ := pullMonoidal f
  have hμ : μ (pull f) (dual E) E =
      (smallEtaleDerivedPullbackTensorIso f).inv.app (dual E, E) := by
    have hδ := Functor.Monoidal.δ_μ (pull f) (dual E) E
    rw [pullMonoidal_δ] at hδ
    exact ((Iso.eq_inv_comp ((smallEtaleDerivedPullbackTensorIso f).app (dual E, E))).2 hδ).trans
      (Category.comp_id _)
  rw [hμ, ← AlgebraicSpace.pullTensorIso_inv]
  let e : (pull f).obj (structureObj X) ⟶ 𝟙_ (D B S hS Y) := η (pull f)
  have h₀ : ((tensor Y).map (sheafHomPullbackMap f E (structureObj X))).app ((pull f).obj E) ≫
      Reflexivity.evalMap ((pull f).obj E) ((pull f).obj (structureObj X)) =
      (AlgebraicSpace.pullTensorIso f (sheafHomObj E (structureObj X)) E).inv ≫
        (pull f).map (Reflexivity.evalMap E (structureObj X)) :=
    (Reflexivity.homEquiv_symm_eq _).symm.trans
      (Reflexivity.transpose_sheafHomPullbackMap f E (structureObj X))
  have h₁ : ((tensor Y).map (sheafHomPullbackMap f E (structureObj X) ≫
      ((AlgebraicSpace.sheafHom Y).obj (op ((pull f).obj E))).map e)).app ((pull f).obj E) ≫
        Reflexivity.evalMap ((pull f).obj E) (𝟙_ (D B S hS Y)) =
      (AlgebraicSpace.pullTensorIso f (sheafHomObj E (structureObj X)) E).inv ≫
        (pull f).map (Reflexivity.evalMap E (structureObj X)) ≫ e := by
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      Reflexivity.map_sheafHom_map_comp_evalMap, reassoc_of% h₀]
  rw [whiskerRight_monoidalD, ← Reflexivity.evalMap_eq, ← Reflexivity.evalMap_eq]
  exact h₁

/-- The evaluation of the exact pairing `exactPairingDqc` is, in `D(𝒪_X)`, the counit
`R𝓗om(E, 𝒪_X) ⊗^L E ⟶ 𝒪_X` of the adjunction `- ⊗^L E ⊣ R𝓗om(E, -)`. -/
theorem exactPairingDqc_evaluation_hom (E : (Dqc X).FullSubcategory) (hE : Perf X E.obj) :
    letI := monoidalD X
    letI := monoidalDqc X
    (@ExactPairing.evaluation (Dqc X).FullSubcategory _ _ E (dualQc E hE)
      (exactPairingDqc E hE)).hom = (tensorSheafHomAdj E.obj).counit.app (𝟙_ (D B S hS X)) := by
  let _ := monoidalD X
  let _ := monoidalDqc X
  let _ := ιMonoidalDqc X
  let _ : ExactPairing ((Dqc X).ι.obj E) ((Dqc X).ι.obj (dualQc E hE)) := exactPairingD E.obj hE
  refine ((Dqc X).ι.map_preimage _).trans ?_
  exact (Category.id_comp _).trans
    ((Category.comp_id _).trans (exactPairingD_evaluation E.obj hE))

/-- **The dual of a perfect complex commutes with pullback**: for `f : Y ⟶ X` and `E ∈ D_qc(X)`
perfect, the canonical morphism `Lf^*(E^∨) ⟶ (Lf^*E)^∨` as an isomorphism of `D_qc(Y)`
([GL26, Lemma 2.16 (1)] at `𝒪_X`). -/
def pullDualQcIso (f : Y ⟶ X) (E : (Dqc X).FullSubcategory) (hE : Perf X E.obj)
    (hfE : Perf Y ((pullQc f).obj E).obj) :
    (pullQc f).obj (dualQc E hE) ≅ dualQc ((pullQc f).obj E) hfE :=
  letI := monoidalD X
  letI := monoidalD Y
  letI := pullMonoidal f
  haveI h : IsIso (sheafHomPullbackMap f E.obj (structureObj X)) :=
    isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect f E.obj hE (structureObj X)
  (ObjectProperty.fullyFaithfulι _).preimageIso (@asIso _ _ _ _ (pullDualHom f E.obj)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h (Functor.map_isIso _ (η (pull f)))))

/-- The isomorphism `Lf^*(E^∨) ≅ (Lf^*E)^∨` of `D_qc(Y)` is compatible with the evaluations of the
exact pairings `(E, E^∨)` and `(Lf^*E, (Lf^*E)^∨)`. -/
theorem pullDualQcIso_evaluation (f : Y ⟶ X) (E : (Dqc X).FullSubcategory) (hE : Perf X E.obj)
    (hfE : Perf Y ((pullQc f).obj E).obj) :
    letI := monoidalDqc X
    letI := monoidalDqc Y
    letI := (symmetricDqc X).toBraidedCategory
    letI := (symmetricDqc Y).toBraidedCategory
    letI := pullQcBraided f
    letI := exactPairingDqc E hE
    letI := exactPairingDqc ((pullQc f).obj E) hfE
    (pullDualQcIso f E hE hfE).hom ▷ (pullQc f).obj E ≫
        ε_ ((pullQc f).obj E) (dualQc ((pullQc f).obj E) hfE) =
      μ (pullQc f) (dualQc E hE) E ≫ (pullQc f).map (ε_ E (dualQc E hE)) ≫ η (pullQc f) := by
  apply ObjectProperty.hom_ext
  let _ := monoidalD X
  let _ := monoidalD Y
  let _ := pullMonoidal f
  let _ := monoidalDqc X
  let _ := exactPairingDqc E hE
  change pullDualHom f E.obj ▷ (pull f).obj E.obj ≫ _ =
    μ (pull f) (dual E.obj) E.obj ≫ (pull f).map (ε_ E (dualQc E hE)).hom ≫ η (pull f)
  rw [exactPairingDqc_evaluation_hom E hE]
  refine Eq.trans ?_ (pullDualHom_evaluation f E.obj)
  have h := exactPairingDqc_evaluation_hom ((pullQc f).obj E) hfE
  dsimp only [pullQc_obj_obj] at h
  exact congrArg (fun k ↦ pullDualHom f E.obj ▷ (pull f).obj E.obj ≫ k) h

end DCAG.Mates
