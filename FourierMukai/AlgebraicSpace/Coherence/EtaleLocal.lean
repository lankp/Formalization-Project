/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.AlgebraicSpace.Conservative.Flat
import FourierMukai.WeakApproximability.AlgebraicSpace.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModulePullback
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentSectionApproximation

/-!
# Coherence of the cohomology sheaves is étale local (Stacks 07UB), for algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5:
piece **P1** of the proof of **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`,
`f^! D^+_coh ⊆ D^+_coh`; proved in `FourierMukaiFull`,
`Duality.upperShriekPreservesDplusCohStatement_holds`), where coherence is
checked on étale presentations.  The statement is Stacks 07UB (coherence of a module on a locally
Noetherian algebraic space is étale local), applied to the cohomology sheaves of an object of
`D_qc`.

## Definitions

* `DplusCoh X` (`D^+_coh(X)`): the objects of `D(𝒪_X)` that are cohomologically bounded below
  with coherent cohomology sheaves, AxiomMath's `derivedCategoryBPlus` for `Spaces.coh X`
  (quasi-coherent and coherent in the sense of Stacks 03DL (8), the body of AxiomMath's
  `Space.IsCoherent`, Stacks 07UA).  It is stated through the cohomology sheaves, not through
  pseudo-coherence (which forces boundedness above).
* `DbCohH X`: the same with "bounded" (`derivedCategoryBBounded`).  On a Noetherian space this is
  `Dbcoh.DbCohAx` and GL26's `D^b_coh` (`Dbcoh.dbCoh_iff_of_isNoetherian`, Stacks 08IK).

## What is proved

* `dplusCoh_pull_of_isFlat`, `dbCohH_pull_of_isFlat`: for `t : V ⟶ Y` flat (in particular étale)
  with `V` locally Noetherian, `Lt^*` maps `D^+_coh(Y)` into `D^+_coh(V)` and `D^b_coh(Y)` into
  `D^b_coh(V)`.
* `dplusCoh_of_pull_chart`, `dbCohH_of_pull_chart`: for `Y` locally Noetherian, an étale scheme
  chart `U` of `Y` surjective on points, `t : U ⟶ Y` its structure morphism
  (`chartToSpace B S hS Y U`) and `E ∈ D_qc(Y)`: if `Lt^*E ∈ D^+_coh(U)` then `E ∈ D^+_coh(Y)`,
  and the same for `D^b_coh`.
* The steps on one cohomology sheaf: `isZero_homology_pull_of_isFlat`,
  `coh_homology_pull_of_isFlat`, `isZero_homology_of_pull_chart`, `coh_homology_of_pull_chart`.

## Proof

`Hⁿ(Lt^*E) ≅ t^*Hⁿ(E)` for `t` flat (`Conservative.homologyPullIsoOfIsFlat`).  Forward: `t^*` of a
coherent module is coherent (AxiomMath's `isCoherent_modulePullback_of_hasEtaleLocalProperty`) and
`t^*0 = 0`.  Converse: `t^*F ≅ F|_U` for
`t` étale (AxiomMath's `modulePullbackIsoEtaleModulePullback`, Stacks 03LW, in the closure), a
quasi-coherent `F` with `F|_U` coherent is coherent (AxiomMath's
`isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`), and a
quasi-coherent `F` with `t^*F = 0` is zero for `t` flat and surjective
(`Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective`).

## Form of the chart

The converse is stated for an object `U` of the small étale site of `Y` (an étale *scheme*
chart, AxiomMath's `SmallEtale`), the form of AxiomMath's 07UB.  A morphism
`t : h_T ⟶ Y` from a scheme `T` of the site that is étale gives such a chart (AxiomMath's
`isEtaleChart_of_isEtale`, outside the import closure of `FourierMukaiSpaces`), with
`chartSpace = h_T` and `chartToSpace = t`.

## Inputs

AxiomMath theorems: `AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`,
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`,
`LP26.SupportEmptyInput`, `LP26.CoherentOfIsoInput`.

## Non-vacuity

`FourierMukai/AlgebraicSpace/Coherence/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Coherence

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`D^+_coh(X)`**: the objects of `D(𝒪_X)` that are cohomologically bounded below and whose
cohomology sheaves are coherent (`Spaces.coh`: quasi-coherent and coherent, Stacks 07UA). -/
abbrev DplusCoh (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryBPlus (coh X)

/-- **`D^b_coh(X)`**, through the cohomology sheaves: cohomologically bounded with coherent
cohomology sheaves. -/
abbrev DbCohH (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryBBounded (coh X)

variable (hiso : LP26.CoherentOfIsoInput B S hS)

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
    (Conservative.homologyPullIsoOfIsFlat t ht n E)

include hiso ht in
/-- For `t : V ⟶ Y` flat with `V` locally Noetherian, if `Hⁿ(E)` is coherent then `Hⁿ(Lt^*E)` is
coherent (Stacks 07UB; AxiomMath's `isCoherent_modulePullback_of_hasEtaleLocalProperty`). -/
theorem coh_homology_pull_of_isFlat
    (hV : HasEtaleLocalProperty B S hS V.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    (E : D B S hS Y) (n : ℤ)
    (h : coh Y ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E)) :
    coh V ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) n).obj
      ((pull t).obj E)) := by
  have hc : IsCoherent B S hS V.1 V.2 ((modulePullback B S hS t).obj
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E)) :=
    isCoherent_modulePullback_of_hasEtaleLocalProperty B S hS t hV _
      { toIsQuasicoherentOnSite := h.1, toIsCoherentOnSite := h.2 }
  let e := (Conservative.homologyPullIsoOfIsFlat t ht n E).symm
  exact ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso e hc.toIsQuasicoherentOnSite,
    hiso V e hc.toIsCoherentOnSite⟩

include hiso ht in
/-- **Stacks 07UB for `D^+_coh`, pullback**: for `t : V ⟶ Y` flat with `V` locally Noetherian,
`Lt^*` maps `D^+_coh(Y)` into `D^+_coh(V)`. -/
theorem dplusCoh_pull_of_isFlat
    (hV : HasEtaleLocalProperty B S hS V.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : DplusCoh Y E) : DplusCoh V ((pull t).obj E) := by
  obtain ⟨⟨n₀, h₀⟩, hc⟩ := hE
  exact ⟨⟨n₀, fun n hn => isZero_homology_pull_of_isFlat t ht E n (h₀ n hn)⟩,
    fun n => coh_homology_pull_of_isFlat hiso t ht hV E n (hc n)⟩

include hiso ht in
/-- **Stacks 07UB for `D^b_coh`, pullback**: for `t : V ⟶ Y` flat with `V` locally Noetherian,
`Lt^*` maps `D^b_coh(Y)` into `D^b_coh(V)`. -/
theorem dbCohH_pull_of_isFlat
    (hV : HasEtaleLocalProperty B S hS V.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : DbCohH Y E) : DbCohH V ((pull t).obj E) := by
  obtain ⟨⟨⟨n₀, h₀⟩, ⟨n₁, h₁⟩⟩, hc⟩ := hE
  exact ⟨⟨⟨n₀, fun n hn => isZero_homology_pull_of_isFlat t ht E n (h₀ n hn)⟩,
      ⟨n₁, fun n hn => isZero_homology_pull_of_isFlat t ht E n (h₁ n hn)⟩⟩,
    fun n => coh_homology_pull_of_isFlat hiso t ht hV E n (hc n)⟩

end Pull

section Descent

variable (hempty : LP26.SupportEmptyInput B S hS)
  (Y : AlgebraicSpaces B S hS) (U : SmallEtale B S hS Y.1)
  (hsurj : IsSurjective B S hS U.1.hom)

include hempty hsurj in
/-- For an étale scheme chart `t : U ⟶ Y` surjective on points and `E ∈ D_qc(Y)`,
`Hⁿ(Lt^*E) = 0` implies `Hⁿ(E) = 0` (Lemma 2.15). -/
theorem isZero_homology_of_pull_chart (E : D B S hS Y) (hE : Dqc Y E) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS (chartSpace B S hS Y U).1 (chartSpace B S hS Y U).2) n).obj
        ((pull (chartToSpace B S hS Y U)).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E) :=
  Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective hempty
      (chartToSpace B S hS Y U)
    (isFlat_of_isEtale B S hS (isEtale_chartToSpace B S hS Y U)) hsurj E n (hE n) h

include hiso hsurj in
/-- For `Y` locally Noetherian, an étale scheme chart `t : U ⟶ Y` surjective on points and
`E ∈ D_qc(Y)`, if `Hⁿ(Lt^*E)` is coherent then `Hⁿ(E)` is coherent (Stacks 07UB (5); AxiomMath's
`isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`). -/
theorem coh_homology_of_pull_chart
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    (E : D B S hS Y) (hE : Dqc Y E) (n : ℤ)
    (h : coh (chartSpace B S hS Y U) ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS (chartSpace B S hS Y U).1 (chartSpace B S hS Y U).2) n).obj
        ((pull (chartToSpace B S hS Y U)).obj E))) :
    coh Y ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E) := by
  have : Fact (HasEtaleLocalProperty B S hS Y.1
      (fun W : Scheme.{u} => IsLocallyNoetherian W)) := ⟨hY⟩
  have ht := isEtale_chartToSpace B S hS Y U
  let e := Conservative.homologyPullIsoOfIsFlat (chartToSpace B S hS Y U)
      (isFlat_of_isEtale B S hS ht) n E ≪≫
    (modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS Y U) ht).app
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) n).obj E)
  have hc := isCoherent_of_isCoherent_etaleModulePullback_chartToSpace B S hS Y U hsurj _ (hE n)
    { toIsQuasicoherentOnSite := SheafOfModules.IsQuasicoherentOnSite.of_iso e h.1
      toIsCoherentOnSite := hiso _ e h.2 }
  exact ⟨hc.toIsQuasicoherentOnSite, hc.toIsCoherentOnSite⟩

include hiso hsurj hempty in
/-- **Stacks 07UB for `D^+_coh`, descent**: for `Y` locally Noetherian, an étale scheme chart
`t : U ⟶ Y` surjective on points and `E ∈ D_qc(Y)`, if `Lt^*E ∈ D^+_coh(U)` then
`E ∈ D^+_coh(Y)`. -/
theorem dplusCoh_of_pull_chart
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : Dqc Y E)
    (h : DplusCoh (chartSpace B S hS Y U) ((pull (chartToSpace B S hS Y U)).obj E)) :
    DplusCoh Y E := by
  obtain ⟨⟨n₀, h₀⟩, hc⟩ := h
  exact ⟨⟨n₀, fun n hn => isZero_homology_of_pull_chart hempty Y U hsurj E hE n
      (h₀ n hn)⟩,
    fun n => coh_homology_of_pull_chart hiso Y U hsurj hY E hE n (hc n)⟩

include hiso hsurj hempty in
/-- **Stacks 07UB for `D^b_coh`, descent**: for `Y` locally Noetherian, an étale scheme chart
`t : U ⟶ Y` surjective on points and `E ∈ D_qc(Y)`, if `Lt^*E ∈ D^b_coh(U)` then
`E ∈ D^b_coh(Y)`. -/
theorem dbCohH_of_pull_chart
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun W : Scheme.{u} => IsLocallyNoetherian W))
    {E : D B S hS Y} (hE : Dqc Y E)
    (h : DbCohH (chartSpace B S hS Y U) ((pull (chartToSpace B S hS Y U)).obj E)) :
    DbCohH Y E := by
  obtain ⟨⟨⟨n₀, h₀⟩, ⟨n₁, h₁⟩⟩, hc⟩ := h
  exact ⟨⟨⟨n₀, fun n hn => isZero_homology_of_pull_chart hempty Y U hsurj E hE n
        (h₀ n hn)⟩,
      ⟨n₁, fun n hn => isZero_homology_of_pull_chart hempty Y U hsurj E hE n
        (h₁ n hn)⟩⟩,
    fun n => coh_homology_of_pull_chart hiso Y U hsurj hY E hE n (hc n)⟩

end Descent

end RelativeFM.Spaces.Coherence
