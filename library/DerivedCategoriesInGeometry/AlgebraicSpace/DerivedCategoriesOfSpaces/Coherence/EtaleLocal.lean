/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSectionApproximation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.ElementaryDistinguishedSquare

/-!
# Coherence of the cohomology sheaves is étale local

The step of [GL26, Lemma 5.15] (`lem:upper_shriek_coherent_cohomology`, `f^! D^+_coh ⊆ D^+_coh`;
`Duality.dplusCoh_upperShriek_obj`) in which coherence is checked on étale presentations.  The
statement is Stacks 07UB (coherence of a module on a locally Noetherian algebraic space is étale
local), applied to the cohomology sheaves of an object of `D_qc`.

## Main definitions

* `DplusCoh X` (`D^+_coh(X)`): the objects of `D(𝒪_X)` that are cohomologically bounded below
  with coherent cohomology sheaves, AxiomMath's `derivedCategoryBPlus` for `AlgebraicSpace.coh X`
  (quasi-coherent and coherent in the sense of Stacks 03DL (8), the body of AxiomMath's
  `Space.IsCoherent`, Stacks 07UA).  It is stated through the cohomology sheaves, not through
  pseudo-coherence (which forces boundedness above).  It is defined in
  `AlgebraicSpace/DerivedCategoriesOfSpaces/DerivedCategory/Defs.lean`.
* `D^b_coh(X)` is written `derivedCategoryBBounded (coh X)`: the same with "bounded".  On a
  Noetherian space this is GL26's `D^b_coh` (`BaseChange.dbCoh_iff_of_isNoetherian`, Stacks 08IK).

## Main results

* `dplusCoh_pull_of_isFlat`, `derivedCategoryBBounded_coh_pull_of_isFlat`: for `t : V ⟶ Y` flat (in
  particular étale) with `V` locally Noetherian, `Lt^*` maps `D^+_coh(Y)` into `D^+_coh(V)` and
  `D^b_coh(Y)` into `D^b_coh(V)`.
* `dplusCoh_of_pull_chart`, `derivedCategoryBBounded_coh_of_pull_chart`: for `Y` locally Noetherian,
  an étale scheme chart `U` of `Y` surjective on points, `t : U ⟶ Y` its structure morphism
  (`chartToSpace B S hS Y U`) and `E ∈ D_qc(Y)`: if `Lt^*E ∈ D^+_coh(U)` then `E ∈ D^+_coh(Y)`,
  and the same for `D^b_coh`.
* The steps on one cohomology sheaf: `isZero_homology_pull_of_isFlat`,
  `coh_homology_pull_of_isFlat`, `isZero_homology_of_pull_chart`, `coh_homology_of_pull_chart`.

## Implementation notes

The proof uses AxiomMath's `modulePullbackIsoEtaleModulePullback` (Stacks 03LW).

### Form of the chart

The converse is stated for an object `U` of the small étale site of `Y` (an étale *scheme*
chart, AxiomMath's `SmallEtale`), the form of AxiomMath's 07UB.  A morphism
`t : h_T ⟶ Y` from a scheme `T` of the site that is étale gives such a chart (AxiomMath's
`isEtaleChart_of_isEtale`, outside the import closure of
`DerivedCategoriesAndAlgebraicGeometrySpaces`), with
`chartSpace = h_T` and `chartToSpace = t`.

The proofs use AxiomMath's
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`,
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`,
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`,
`DCAG.SheafOfModules.isCoherentOnSite_of_iso`.

### Non-vacuity

`FourierMukaiTheory/Examples/AlgebraicSpace/Coherence.lean`.

## References

* [GL26] Lemmas 2.15 and 5.15.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DL, 03LW, 07UA, 07UB, 08IK.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Pull

variable {V Y : AlgebraicSpaces B S hS} (t : V ⟶ Y)
  (ht : IsFlat B S hS t.hom)

include ht in
/-- For `t` flat, `Hⁿ(E) = 0` implies `Hⁿ(Lt^*E) = 0`. -/
theorem isZero_homology_pull_of_isFlat (E : D B S hS Y) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E)) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) n).obj
      ((pull t).obj E)) := by
  have : (modulePullback B S hS t).IsLeftAdjoint :=
    (modulePullbackAdjunction B S hS t).isLeftAdjoint
  have : (modulePullback B S hS t).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  exact ((modulePullback B S hS t).map_isZero h).of_iso
    (homologyPullIsoOfIsFlat t ht n E)

include ht in
/-- For `t : V ⟶ Y` flat with `V` locally Noetherian, if `Hⁿ(E)` is coherent then `Hⁿ(Lt^*E)` is
coherent (Stacks 07UB; AxiomMath's `isCoherent_modulePullback_of_hasEtaleLocalProperty`). -/
theorem coh_homology_pull_of_isFlat
    (hV : HasEtaleLocalProperty B S hS V.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W))
    (E : D B S hS Y) (n : ℤ)
    (h : coh Y ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E)) :
    coh V ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) n).obj
      ((pull t).obj E)) := by
  have hc : IsCoherent B S hS V.1 V.2 ((modulePullback B S hS t).obj
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E)) :=
    isCoherent_modulePullback_of_hasEtaleLocalProperty B S hS t hV _
      { toIsQuasicoherentOnSite := h.1, toIsCoherentOnSite := h.2 }
  let e := (homologyPullIsoOfIsFlat t ht n E).symm
  exact ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso e hc.toIsQuasicoherentOnSite,
    DCAG.SheafOfModules.isCoherentOnSite_of_iso e hc.toIsCoherentOnSite⟩

include ht in
/-- **Stacks 07UB for `D^+_coh`, pullback**: for `t : V ⟶ Y` flat with `V` locally Noetherian,
`Lt^*` maps `D^+_coh(Y)` into `D^+_coh(V)`. -/
theorem dplusCoh_pull_of_isFlat
    (hV : HasEtaleLocalProperty B S hS V.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : DplusCoh Y E) : DplusCoh V ((pull t).obj E) := by
  obtain ⟨⟨n₀, h₀⟩, hc⟩ := hE
  exact ⟨⟨n₀, fun n hn ↦ isZero_homology_pull_of_isFlat t ht E n (h₀ n hn)⟩,
    fun n ↦ coh_homology_pull_of_isFlat t ht hV E n (hc n)⟩

include ht in
/-- **Stacks 07UB for `D^b_coh`, pullback**: for `t : V ⟶ Y` flat with `V` locally Noetherian,
`Lt^*` maps `D^b_coh(Y)` into `D^b_coh(V)`. -/
theorem derivedCategoryBBounded_coh_pull_of_isFlat
    (hV : HasEtaleLocalProperty B S hS V.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : DerivedCategoryB.derivedCategoryBBounded (coh Y)
      E) : DerivedCategoryB.derivedCategoryBBounded (coh V) ((pull t).obj E) := by
  obtain ⟨⟨⟨n₀, h₀⟩, ⟨n₁, h₁⟩⟩, hc⟩ := hE
  exact ⟨⟨⟨n₀, fun n hn ↦ isZero_homology_pull_of_isFlat t ht E n (h₀ n hn)⟩,
      ⟨n₁, fun n hn ↦ isZero_homology_pull_of_isFlat t ht E n (h₁ n hn)⟩⟩,
    fun n ↦ coh_homology_pull_of_isFlat t ht hV E n (hc n)⟩

end Pull

section Descent

variable
  (Y : AlgebraicSpaces B S hS) (U : SmallEtale B S hS Y.1)
  (hsurj : IsSurjective B S hS U.1.hom)

include hsurj in
/-- For an étale scheme chart `t : U ⟶ Y` surjective on points and `E ∈ D_qc(Y)`,
`Hⁿ(Lt^*E) = 0` implies `Hⁿ(E) = 0` ([GL26, Lemma 2.15]). -/
theorem isZero_homology_of_pull_chart (E : D B S hS Y) (hE : Dqc Y E) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS (chartSpace B S hS Y U).1 (chartSpace B S hS Y U).2) n).obj
        ((pull (chartToSpace B S hS Y U)).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E) :=
  isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective
      (chartToSpace B S hS Y U)
    (isFlat_of_isEtale B S hS (isEtale_chartToSpace B S hS Y U)) hsurj E n (hE n) h

include hsurj in
/-- For `Y` locally Noetherian, an étale scheme chart `t : U ⟶ Y` surjective on points and
`E ∈ D_qc(Y)`, if `Hⁿ(Lt^*E)` is coherent then `Hⁿ(E)` is coherent (Stacks 07UB (5); AxiomMath's
`isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`). -/
theorem coh_homology_of_pull_chart
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W))
    (E : D B S hS Y) (hE : Dqc Y E) (n : ℤ)
    (h : coh (chartSpace B S hS Y U) ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS (chartSpace B S hS Y U).1 (chartSpace B S hS Y U).2) n).obj
        ((pull (chartToSpace B S hS Y U)).obj E))) :
    coh Y ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E) := by
  have : Fact (HasEtaleLocalProperty B S hS Y.1
      (fun W : Scheme.{u} ↦ IsLocallyNoetherian W)) := ⟨hY⟩
  have ht := isEtale_chartToSpace B S hS Y U
  let e := homologyPullIsoOfIsFlat (chartToSpace B S hS Y U)
      (isFlat_of_isEtale B S hS ht) n E ≪≫
    (modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS Y U) ht).app
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E)
  have hc := isCoherent_of_isCoherent_etaleModulePullback_chartToSpace B S hS Y U hsurj _ (hE n)
    { toIsQuasicoherentOnSite := SheafOfModules.IsQuasicoherentOnSite.of_iso e h.1
      toIsCoherentOnSite := DCAG.SheafOfModules.isCoherentOnSite_of_iso e h.2 }
  exact ⟨hc.toIsQuasicoherentOnSite, hc.toIsCoherentOnSite⟩

include hsurj in
/-- **Stacks 07UB for `D^+_coh`, descent**: for `Y` locally Noetherian, an étale scheme chart
`t : U ⟶ Y` surjective on points and `E ∈ D_qc(Y)`, if `Lt^*E ∈ D^+_coh(U)` then
`E ∈ D^+_coh(Y)`. -/
theorem dplusCoh_of_pull_chart
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : Dqc Y E)
    (h : DplusCoh (chartSpace B S hS Y U) ((pull (chartToSpace B S hS Y U)).obj E)) :
    DplusCoh Y E := by
  obtain ⟨⟨n₀, h₀⟩, hc⟩ := h
  exact ⟨⟨n₀, fun n hn ↦ isZero_homology_of_pull_chart Y U hsurj E hE n
      (h₀ n hn)⟩,
    fun n ↦ coh_homology_of_pull_chart Y U hsurj hY E hE n (hc n)⟩

include hsurj in
/-- **Stacks 07UB for `D^b_coh`, descent**: for `Y` locally Noetherian, an étale scheme chart
`t : U ⟶ Y` surjective on points and `E ∈ D_qc(Y)`, if `Lt^*E ∈ D^b_coh(U)` then
`E ∈ D^b_coh(Y)`. -/
theorem derivedCategoryBBounded_coh_of_pull_chart
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : Dqc Y E)
    (h : DerivedCategoryB.derivedCategoryBBounded (coh (chartSpace B S hS Y U))
      ((pull (chartToSpace B S hS Y U)).obj E)) :
    DerivedCategoryB.derivedCategoryBBounded (coh Y) E := by
  obtain ⟨⟨⟨n₀, h₀⟩, ⟨n₁, h₁⟩⟩, hc⟩ := h
  exact ⟨⟨⟨n₀, fun n hn ↦ isZero_homology_of_pull_chart Y U hsurj E hE n
        (h₀ n hn)⟩,
      ⟨n₁, fun n hn ↦ isZero_homology_of_pull_chart Y U hsurj E hE n
        (h₁ n hn)⟩⟩,
    fun n ↦ coh_homology_of_pull_chart Y U hsurj hY E hE n (hc n)⟩

end Descent

end DCAG.AlgebraicSpace
