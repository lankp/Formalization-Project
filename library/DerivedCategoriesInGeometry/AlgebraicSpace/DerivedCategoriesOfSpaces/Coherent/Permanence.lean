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
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtalePerfectTensorPseudoCoherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.FlatDimension.Perfect

/-!
# Permanence of bounded coherent complexes

Flat pullback and the derived tensor product with a perfect complex preserve the bounded complexes
with coherent cohomology of an algebraic space.

## Main results

* `DCAG.AlgebraicSpace.dbCoh_pull`: flat pullback preserves $D^b_{\operatorname{coh}}$.
* `DCAG.AlgebraicSpace.dbCoh_tensorObj_of_perf`: so does the derived tensor product with a
  perfect complex.
* `DCAG.AlgebraicSpace.dminusCoh_of_dbCoh`: on a Noetherian algebraic space
  $D^b_{\operatorname{coh}} \subseteq D^-_{\operatorname{coh}}$.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 5.1, proof.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' : AlgebraicSpaces B S hS}

/-- Flat pullback preserves bounded pseudo-coherent complexes. -/
theorem dbCoh_pull {f : X' ⟶ X} (hf : IsFlatHom f) {E : D B S hS X} (hE : DbCoh X E) :
    DbCoh X' ((pull f).obj E) :=
  ⟨RelativelyPerfect.dbqc_pull_of_isFlat f hf hE.1,
    isPseudoCoherent_smallEtaleDerivedModulePullback f E hE.2⟩

/-- On a quasi-compact algebraic space, the derived tensor product of a perfect complex and a
bounded pseudo-coherent complex is bounded pseudo-coherent. -/
theorem dbCoh_tensorObj_of_perf (hX : IsQuasiCompactSpace B S hS X.1) {P K : D B S hS X}
    (hP : Perf X P) (hK : DbCoh X K) : DbCoh X (tensorObj P K) :=
  ⟨(Perfectness.hasFiniteFlatDimension_of_perf hX hP).2 K hK.1,
    isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect (Z := X) P K hP hK.2⟩

/-- On a Noetherian algebraic space a bounded pseudo-coherent complex is in
$D^-_{\operatorname{coh}}$. -/
theorem dminusCoh_of_dbCoh (hX : IsNoetherianSpace X)
    {E : D B S hS X} (hE : DbCoh X E) : DminusCoh X E :=
  BaseChange.dminusCoh_of_isPseudoCoherent hX hE.1.2 hE.2

end DCAG.AlgebraicSpace
