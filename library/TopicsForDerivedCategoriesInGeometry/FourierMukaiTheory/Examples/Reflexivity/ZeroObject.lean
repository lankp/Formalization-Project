/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Duality.Compactification
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Perfectness.Locality
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.DplusCoh
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.EtaleLocal
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.EtaleLocalCriterion

/-!
# Derived reflexivity of the zero object

The notions and hypotheses of `library/TopicsForDerivedCategoriesInGeometry/Reflexivity/` are
satisfiable.

* **Derived reflexive complexes** (`isDerivedReflexive_zero`, [GL26, Definition 8.1]): on every
  algebraic space, `0` is derived `0`-reflexive: `R𝓗om(0, 0)` and `R𝓗om(R𝓗om(0, 0), 0)` are zero
  (`R𝓗om(P, -)` is a right adjoint), so the canonical morphism is a morphism between zero objects,
  and `0` is bounded pseudo-coherent.
* **Reflexivity by any isomorphism, and étale locally**
  (`tfae_isDerivedReflexive_pull_hypotheses_satisfiable`, [GL26, Lemma 8.3]): `E` is derived
  `A`-reflexive if it is isomorphic to its double dual in any way, and this is étale local.  Over an
  affine, locally Noetherian base scheme `S`, the base space is Noetherian and `E = A = 0` satisfy
  every hypothesis.
* **Relatively perfect complexes are reflexive**
  (`isIso_reflexMap_and_isDerivedReflexive_upperShriek_hypotheses_satisfiable`, [GL26, Lemma 8.5]):
  for `f` proper, an `f`-perfect pseudo-coherent complex is derived `f^!𝒪_X`-reflexive.  Over the
  same base, `f = 𝟙` is a proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a Nagata
  compactification (`nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable`), and `E = 0` is
  `f`-perfect and pseudo-coherent.
* **The upper shriek of the structure sheaf**
  (`dbCoh_upperShriek_structureQcObj_of_isFlatHom_hypotheses_satisfiable`, [GL26, Example 8.4]): for
  `f` proper and flat, `f^!𝒪_X` lies in `D^b_coh`.  Over the same base, `f = 𝟙` of the base space is
  proper and flat between Noetherian algebraic spaces, with a Nagata compactification.

## Main results

* `DCAG.Examples.isZero_sheafHomObj_right`: `R𝓗om(P, 0)` is zero: `R𝓗om(P, -)` is a right
  adjoint.
* `DCAG.Examples.isBoundedPseudoCoherent_of_isZero`: a zero object of `D(X)` is bounded
  pseudo-coherent.
* `DCAG.Examples.isDerivedReflexive_zero`: `0` is derived `0`-reflexive, on every algebraic space.
* `DCAG.Examples.tfae_isDerivedReflexive_pull_hypotheses_satisfiable`: the hypotheses of
  `tfae_isDerivedReflexive_nonempty_iso_pull` on the spaces and complexes are jointly satisfiable.
* `DCAG.Examples.isIso_reflexMap_and_isDerivedReflexive_upperShriek_hypotheses_satisfiable`:
  the hypotheses of `isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect` are jointly satisfiable.
* `DCAG.Examples.dbCoh_upperShriek_structureQcObj_of_isFlatHom_hypotheses_satisfiable`: the
  hypotheses of `dbCoh_upperShriek_structureQcObj_of_isFlatHom` are jointly satisfiable.
* `DCAG.Examples.tfae_isDerivedReflexive_nonempty_iso_pull_nonVacuity`: non-vacuity of
  `tfae_isDerivedReflexive_nonempty_iso_pull`: over an affine, locally Noetherian base scheme, the
  base space is Noetherian and `E = A = 0` satisfy the hypotheses.

## References

* [GL26] Definition 8.1, Lemmas 8.3 and 8.5, Example 8.4.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open ZeroObject

namespace DCAG.Examples

open DCAG.Reflexivity

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `R𝓗om(P, 0)` is zero: `R𝓗om(P, -)` is a right adjoint. -/
theorem isZero_sheafHomObj_right {X : AlgebraicSpaces B S hS} (P : D B S hS X)
    {A : D B S hS X} (hA : IsZero A) : IsZero (sheafHomObj P A) :=
  have : ((AlgebraicSpace.sheafHom X).obj (op P)).IsRightAdjoint :=
    (tensorSheafHomAdj P).isRightAdjoint
  ((AlgebraicSpace.sheafHom X).obj (op P)).map_isZero hA

/-- A zero object of `D(X)` is bounded pseudo-coherent. -/
theorem isBoundedPseudoCoherent_of_isZero {X : AlgebraicSpaces B S hS} {E : D B S hS X}
    (hE : IsZero E) : IsBoundedPseudoCoherent E :=
  ⟨(dbqc_of_isZero hE).1, isPseudoCoherent_of_isZero hE⟩

/-- **Non-vacuity of Definition 8.1**: `0` is derived `0`-reflexive, on every algebraic space. -/
theorem isDerivedReflexive_zero (X : AlgebraicSpaces B S hS) :
    IsDerivedReflexive (0 : D B S hS X) 0 :=
  ⟨⟨⟨0, (isZero_zero _).eq_of_src _ _,
      (isZero_sheafHomObj_right _ (isZero_zero _)).eq_of_src _ _⟩⟩,
    isBoundedPseudoCoherent_of_isZero (isZero_zero _),
    isBoundedPseudoCoherent_of_isZero (isZero_sheafHomObj_right _ (isZero_zero _))⟩

variable (B S hS) in
/-- The hypotheses of `tfae_isDerivedReflexive_nonempty_iso_pull` ([GL26, Lemma 8.3]) are jointly
satisfiable: over an affine, locally Noetherian base scheme, the base space is Noetherian, and
`E = A = 0` lie in `D^b_coh` with `E` and `R𝓗om(E, A)` bounded pseudo-coherent. -/
theorem tfae_isDerivedReflexive_pull_hypotheses_satisfiable
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace (AlgebraicSpace.baseSpace B S hS) ∧ DbCoh (AlgebraicSpace.baseSpace B S hS)
      0 ∧
      DbCoh (AlgebraicSpace.baseSpace B S hS) 0 ∧ IsBoundedPseudoCoherent
        (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) ∧
      IsBoundedPseudoCoherent (sheafHomObj (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) 0) :=
  ⟨isNoetherianSpace_baseSpace B S hS, dbCoh_of_isZero (isZero_zero _),
    dbCoh_of_isZero (isZero_zero _), isBoundedPseudoCoherent_of_isZero (isZero_zero _),
    isBoundedPseudoCoherent_of_isZero (isZero_sheafHomObj_right _ (isZero_zero _))⟩

variable (B S hS) in
/-- The hypotheses of `isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect` ([GL26, Lemma 8.5]) are
jointly satisfiable: over an affine, locally Noetherian base scheme, `f = 𝟙` of the base space is a
proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a Nagata compactification, and `E = 0` is
`f`-perfect and pseudo-coherent. -/
theorem isIso_reflexMap_and_isDerivedReflexive_upperShriek_hypotheses_satisfiable
    [IsAffine S] [IsLocallyNoetherian S] :
    Duality.IsNoethSepFpHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧ IsProperHom
      (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      Nonempty (Duality.Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))) ∧
      RelativelyPerfect.IsRelativelyPerfect (𝟙 (AlgebraicSpace.baseSpace B S hS)) 0 ∧
        AlgebraicSpace.IsPseudoCoherent (AlgebraicSpace.baseSpace B S hS) 0 :=
  ⟨(nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS).1,
    (nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS).2.1,
    (nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS).2.2,
    isRelativelyPerfect_of_isZero _ (isZero_zero _), isPseudoCoherent_of_isZero (isZero_zero _)⟩

variable (B S hS) in
/-- The hypotheses of `dbCoh_upperShriek_structureQcObj_of_isFlatHom` ([GL26, Example 8.4]: for `f`
proper and flat, `f^!𝒪_X ∈ D^b_coh`) are jointly satisfiable: over an affine, locally Noetherian
base scheme `S`, the identity of the base space is a proper flat morphism of Noetherian algebraic
spaces with a Nagata compactification. -/
theorem dbCoh_upperShriek_structureQcObj_of_isFlatHom_hypotheses_satisfiable
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace (AlgebraicSpace.baseSpace B S hS) ∧ IsProperHom
      (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      IsFlatHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      Nonempty (Duality.Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))) :=
  have h := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable
    (B := B) (S := S) (hS := hS)
  ⟨h.1.1, h.2.1, isFlat_id B S hS (AlgebraicSpace.baseSpace B S hS).2, h.2.2⟩

variable (B S hS) in
/-- **Non-vacuity of Lemma 8.3**: over an affine, locally Noetherian base scheme, the base space is
Noetherian and `E = A = 0` satisfy the hypotheses. -/
theorem tfae_isDerivedReflexive_nonempty_iso_pull_nonVacuity
    [IsAffine S] [IsLocallyNoetherian S] :
    AlgebraicSpace.IsNoetherianSpace (AlgebraicSpace.baseSpace B S hS) ∧
      DbCoh (AlgebraicSpace.baseSpace B S hS) 0 ∧
      DbCoh (AlgebraicSpace.baseSpace B S hS) 0 ∧ IsBoundedPseudoCoherent
        (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) ∧
      IsBoundedPseudoCoherent (sheafHomObj (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) 0) :=
  tfae_isDerivedReflexive_pull_hypotheses_satisfiable B S hS

end DCAG.Examples
