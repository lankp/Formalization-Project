/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.FiniteLocallyFreeBiproduct
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Pullback
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.UpperTimes
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# Base change for relative duals

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`), **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`):
for a fibered square of Noetherian algebraic spaces `g' : X' ⟶ X`, `f' : X' ⟶ S'`, `f : X ⟶ S`,
`g : S' ⟶ S` with `f` proper and flat, `g` quasi-affine and `E ∈ D^b_coh(X)` `f`-perfect, the
canonical morphism

`θ_E : L(g')^* 𝐑𝓗om(E, f^!𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, L(g')^* f^!𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, (f')^!𝒪_{S'})`

(the pullback–Hom morphism, then `𝐑𝓗om(1, β_{f,g}(𝒪_S))`) is an isomorphism.
(In this file the spaces are named as in `UpperTimes.lean`: `f : Y ⟶ X`, `g : X' ⟶ X`.)

## Main definitions

* `relativeDualBaseChange … E`, **the morphism `θ_E`**, for a fibered square of quasi-compact
  quasi-separated spaces with invertible `θ_□`, coherators of `Y`, `Y'` (GL26 Lemma 2.11:
  `𝐑𝓗om = qcHom`) and any `E ∈ D_qc(Y)`: GL26's composite, with `f^× ≅ f^!` (Lemma 2.22), the
  first morphism `InternalHom.qcHomPullbackMap` (GL26 Lemma 2.16) and the second
  `𝐑𝓗om(1, -)` of `betaStructure`, i.e. of `β_{f,g}(𝒪_S)` (`upperTimesBeta`) followed by
  `(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`.

**Lemma 9.2**, that `θ_E` is an isomorphism for `E ∈ D^b_coh` `f`-perfect and `g` quasi-affine, is
`isIso_relativeDualBaseChange` (`RelativeDualizingBaseChange.lean`).  Its proof tests `θ_E` after
`Rf'_*` and a twist by the pullback of a compact generator, where the duality between `Rf_*` and
`f^×` ([Stacks, Tag 0GG5]) and the compatibilities of `θ_□`, `β_□` with the cup products and the
traces ([Stacks, Tags 0H9A, 0E5L]) identify it.

## Implementation notes

### Non-vacuity

`FourierMukaiTheory/Examples/BaseChange/RelativeDual.lean`
(`DCAG.Examples.isIso_relativeDualBaseChange_nonVacuity`): the hypotheses of Lemma 9.2 hold
on the identity square of the base space.  A coherator, a right adjoint of `D_qc(X) ⟶ D(X)`, exists
for every quasi-compact quasi-separated `X` (`coheratorAdj`, [Stacks, Tag 0CR4]).

## References

* [GL26] Lemmas 2.11, 2.16 and 9.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08JF, 0CR4, 0E5L, 0GG5, 0H9A.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace

open DCAG.IntegralTransform DCAG.Mates DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `Lg^*𝒪_X ≅ 𝒪_{X'}` in `D_qc(X')` (AxiomMath's `derivedPullbackUnitIsoGeneral`). -/
def pullStructureQcIso {X' X : AlgebraicSpaces B S hS} (g : X' ⟶ X) :
    (pullQc g).obj (structureQcObj X) ≅ structureQcObj X' :=
  ObjectProperty.isoMk _ (smallEtaleDerivedPullbackUnitIso B S hS g)

variable {Y X X' Y' : Sp B S hS} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (sq : IsPullback g'.hom f'.hom f.hom g.hom)
  (hθ : IsIso (dqcPullPushData.theta (commSq_of_isPullback sq)))
  {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
  {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')

/-- `L(g')^* f^×𝒪_S ⟶ (f')^×𝒪_{S'}`: the base change morphism `β_{f,g}(𝒪_S)` of Lemma 9.1
(`upperTimesBeta`) followed by `(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`. -/
def betaStructure :
    (pullQc g'.hom).obj ((upperTimes f).obj (structureQcObj X.obj)) ⟶
      (upperTimes f').obj (structureQcObj X'.obj) :=
  (upperTimesBeta sq hθ).app (structureQcObj X.obj) ≫
    (upperTimes f').map (pullStructureQcIso g.hom).hom

/-- `betaStructure` is `β_{f,g}(𝒪_S)` followed by `(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`. -/
theorem betaStructure_eq :
    betaStructure sq hθ =
      (upperTimesBeta sq hθ).app (structureQcObj X.obj) ≫
        (upperTimes f').map (pullStructureQcIso g.hom).hom :=
  rfl

/-- **The morphism `θ_E` of Lemma 9.2** (`lem:base_change_relative_dualizing_complex`,
`eq:base_change_relative_dual`): `L(g')^* 𝐑𝓗om(E, f^×𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, (f')^×𝒪_{S'})`, the
pullback–Hom morphism `qcHomPullbackMap` (GL26 Lemma 2.16) followed by `𝐑𝓗om(L(g')^*E, -)` of
`betaStructure`.  (`f^× ≅ f^!` for proper `f`, Lemma 2.22.) -/
def relativeDualBaseChange (E : (Dqc Y.obj).FullSubcategory) :
    (pullQc g'.hom).obj
        ((qcHom adjY E).obj ((upperTimes f).obj (structureQcObj X.obj))) ⟶
      (qcHom adjY' ((pullQc g'.hom).obj E)).obj
        ((upperTimes f').obj (structureQcObj X'.obj)) :=
  qcHomPullbackMap g'.hom adjY adjY' E
      ((upperTimes f).obj (structureQcObj X.obj)) ≫
    (qcHom adjY' ((pullQc g'.hom).obj E)).map (betaStructure sq hθ)

/-- `θ_E` is the pullback–Hom morphism followed by `𝐑𝓗om(L(g')^*E, -)` of `betaStructure`. -/
theorem relativeDualBaseChange_eq (E : (Dqc Y.obj).FullSubcategory) :
    relativeDualBaseChange sq hθ adjY adjY' E =
      qcHomPullbackMap g'.hom adjY adjY' E ((upperTimes f).obj (structureQcObj X.obj)) ≫
        (qcHom adjY' ((pullQc g'.hom).obj E)).map (betaStructure sq hθ) :=
  rfl

end DCAG.BaseChange
