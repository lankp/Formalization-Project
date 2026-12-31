/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Divisors.ReflexiveStalk.Basic
import SchemeTheory.Divisors.NormInvertible.Recognition
import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NoetherianOfProper
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperMorphismSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentIffCoherentHomology
import Preliminaries.Tags.Attribute

/-!
# Bounded coherent cohomology on Noetherian spaces

The coherent modules and the bounded derived category with coherent cohomology of a Noetherian
algebraic space, and the direct image along a proper morphism.

## Main definitions

* `BaseChange.DbCohC`: `D^b_Coh(X)` in AxiomMath's sense: the bounded objects of `D(𝒪_X)` all of
  whose cohomology sheaves are coherent (`derivedCategoryBBounded` of its `isCoherent`, the form in
  which Stacks 08GK is stated).

## Main results

* `Duality.coh_iff_isCoherent`: `coh X` (quasi-coherent and coherent on the small étale site) is
  AxiomMath's `IsCoherent`.
* `DirectImageLocalization.coh_eq_isCoherent`: the class `coh X` is AxiomMath's class of coherent
  modules.
* `DirectImageLocalization.isWeakSerre_coh`: the coherent modules on an algebraic space are a weak
  Serre class.
* `DirectImageLocalization.isClosedUnderIsomorphisms_dminusCoh`: `D^-_coh(X)` is closed under
  isomorphisms in `D(X)`.
* `BaseChange.dbCoh_iff_of_isNoetherian`: Stacks 08IK, bounded form: on a Noetherian algebraic
  space, `D^b_coh(X)` (`DbCoh X`, the bounded pseudo-coherent objects of `D_qc(X)`) is the bounded
  objects of `D(𝒪_X)` all of whose cohomology sheaves are coherent.
* `BaseChange.dbCoh_push_of_isProper`: `Rf_*` preserves `D^b_Coh` along a proper morphism to a
  Noetherian space (Stacks 08GK, with 08IK on both sides): for `f : Y ⟶ X` proper, `X` Noetherian
  and `M ∈ D^b_qc(Y)` pseudo-coherent, `Rf_*M ∈ D^b_qc(X)` is pseudo-coherent.
* `DirectImageLocalization.dbCoh_push`: Lemma 2.9 (2) (`lem:basic-coh`), second claim: for a proper
  morphism `f : Y ⟶ X` to a Noetherian algebraic space, `Rf_*` maps `D^b_coh(Y)` into `D^b_coh(X)`
  (Stacks 08GK).

## References

* [Lan26m] Lank, *Bondal–Orlov localization for klt type singularities*
* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.Duality

attribute [local instance 20000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance 100] HasDerivedCategory.standard
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

/-- `coh X` (quasi-coherent and coherent on the small étale site) is AxiomMath's `IsCoherent`. -/
theorem coh_iff_isCoherent (X : AlgebraicSpaces B S hS)
    (M : AlgebraicGeometry.Space.Modules.{u, u} B S hS X.1 X.2) :
    AlgebraicSpace.coh X M ↔ AlgebraicGeometry.Space.IsCoherent B S hS X.1 X.2 M :=
  AlgebraicSpace.coh_iff.trans
    ⟨fun h ↦ { toIsQuasicoherentOnSite := h.1, toIsCoherentOnSite := h.2 },
      fun h ↦ ⟨h.toIsQuasicoherentOnSite, h.toIsCoherentOnSite⟩⟩

end DCAG.Duality

namespace DCAG.DirectImageLocalization

open CategoryTheory.Pretriangulated _root_.DerivedCategory DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

variable {X Y : AlgebraicSpaces B S hS}

/-- The class `coh X` is AxiomMath's class of coherent modules. -/
theorem coh_eq_isCoherent (X : AlgebraicSpaces B S hS) :
    coh X = isCoherent.{u, u} B S hS X.1 X.2 := by
  ext M
  exact Duality.coh_iff_isCoherent X M

/-- The coherent modules on an algebraic space are a weak Serre class. -/
theorem isWeakSerre_coh (X : AlgebraicSpaces B S hS) : WeakSerre.IsWeakSerre (coh X) := by
  rw [coh_eq_isCoherent]
  exact isWeakSerre_isCoherent B S hS X.1 X.2

/-- `D^-_coh(X)` is closed under isomorphisms in `D(X)`. -/
instance isClosedUnderIsomorphisms_dminusCoh (X : AlgebraicSpaces B S hS) :
    (DminusCoh X).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryBMinus_isClosedUnderIsomorphisms (coh X) (isWeakSerre_coh X)

end DCAG.DirectImageLocalization

namespace DCAG.BaseChange

section

open DerivedCategoryB DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

/-- **`D^b_Coh(X)`** in AxiomMath's sense: the bounded objects of `D(𝒪_X)` all of whose cohomology
sheaves are coherent (`derivedCategoryBBounded` of its `isCoherent`, the form in which Stacks 08GK
is stated).  On a Noetherian space it is `DbCoh X` (`dbCoh_iff_of_isNoetherian`, Stacks 08IK).  An
abbreviation that fixes the type `D B S hS X`, in which instances are found. -/
abbrev DbCohC (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2)

/-- **Stacks 08IK, bounded form**: on a Noetherian algebraic space, `D^b_coh(X)` (`DbCoh X`, the
bounded pseudo-coherent objects of `D_qc(X)`) is the bounded objects of `D(𝒪_X)` all of whose
cohomology sheaves are coherent. -/
theorem dbCoh_iff_of_isNoetherian {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) (E : D B S hS X) :
    DbCoh X E ↔ DbCohC X E := by
  constructor
  · rintro ⟨hb, hpc⟩
    exact ⟨hb.1, ((Space.isPseudoCoherent_iff_isCoherent_homology X hX
      ⟨E, hb.2⟩).1 hpc).2⟩
  · intro h
    have hq : Dqc X E := fun i ↦ (h.2 i).toIsQuasicoherentOnSite
    exact ⟨⟨h.1, hq⟩,
      (Space.isPseudoCoherent_iff_isCoherent_homology X hX ⟨E, hq⟩).2
        ⟨h.1.2, h.2⟩⟩

end

section

open DerivedCategoryB DCAG.AlgebraicSpace DCAG.Perfectness

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance 5000] modulePushforward_additive

/-- **`Rf_*` preserves `D^b_Coh` along a proper morphism to a Noetherian space** (Stacks 08GK,
with 08IK on both sides): for `f : Y ⟶ X` proper, `X` Noetherian and `M ∈ D^b_qc(Y)`
pseudo-coherent, `Rf_*M ∈ D^b_qc(X)` is pseudo-coherent.  The cohomology sheaves of `M` are
coherent (08IK), hence of finite type, hence have support proper over `X` (`f` proper). -/
theorem dbCoh_push_of_isProper
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    {M : D B S hS Y} (hM : DbCoh Y M) : DbCoh X ((push f).obj M) := by
  have hY : IsNoetherianSpace Y :=
    AlgebraicGeometry.Space.isNoetherian_of_isProper Y.2 X.2 hX f.hom hf
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have hMc := (dbCoh_iff_of_isNoetherian hY M).1 hM
  have hR := Space.derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport B S hS f
    hf.2.1.1 hX M hMc fun i ↦ by
    have : SheafOfModules.IsCoherentOnSite
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj M) :=
      (hMc.2 i).toIsCoherentOnSite
    have := Space.isFiniteTypeOnSite_of_isCoherentOnSite B S hS Y
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj M)
    exact Space.hasProperSupport_toSheaf_of_isProper B S hS Y.2 X.2 f.hom hf.2.1.1 hf _
  have hD := (dbCoh_iff_of_isNoetherian hX _).2 hR
  have e := ((smallEtaleDerivedModulePushforwardIso B S hS f).app M).symm
  exact ⟨Perfectness.dbqc_of_iso e hD.1, isPseudoCoherent_of_iso e hD.2⟩

end

end DCAG.BaseChange

namespace DCAG.DirectImageLocalization

open CategoryTheory.Pretriangulated _root_.DerivedCategory DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

variable {X Y : AlgebraicSpaces B S hS}

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), second claim: for a proper morphism `f : Y ⟶ X` to a
Noetherian algebraic space, `Rf_*` maps `D^b_coh(Y)` into `D^b_coh(X)` (Stacks 08GK).

Source statement: The functor $\mathbf{R}f_\ast$ maps [...] $D^b_{\operatorname{coh}}(Y)$ into
$D^b_{\operatorname{coh}}(X)$. -/
@[paper Lan26m "lem:basic-coh" "(bounded)"]
theorem dbCoh_push (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    DbCoh Y ≤ (DbCoh X).inverseImage (push f) :=
  fun _ hE ↦ BaseChange.dbCoh_push_of_isProper f hX hf hE

end DCAG.DirectImageLocalization
