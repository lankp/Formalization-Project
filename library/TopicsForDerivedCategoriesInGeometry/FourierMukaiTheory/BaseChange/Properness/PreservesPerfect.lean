/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NoetherianOfProper
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperMorphismSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
public import TopicsForDerivedCategoriesInGeometry.Perfectness.FibreBounds
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded

/-!
# GL26 Lemma 5.7 (`lem:f_perf_implies_perf_preserved`) over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`), **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`): for a proper
morphism `f : Y ⟶ X` of Noetherian algebraic spaces and a pseudo-coherent `E ∈ D_qc(Y)`, if `E`
is `f`-perfect then `E` is `f`-quasi-perfect.

## Main results

* `isQuasiPerfect_of_isRelativelyPerfect`: Lemma 5.7, from GL26 Proposition 3.12, (3) ⇒ (1)
  (`prop:perfectness`, `Perfectness.perf_of_tensorPointBounded`: GL26's implication, for a
  quasi-compact quasi-separated `X` and a pseudo-coherent `E ∈ D^b_qc(X)`).
* The tools: on a Noetherian space `D^b_qc ∩ pseudo-coherent = D^b_Coh`
  (`dbCoh_iff_of_isNoetherian`, Stacks 08IK); `Rf_*` of a bounded pseudo-coherent object
  along a proper morphism of Noetherian spaces is bounded and pseudo-coherent
  (`dbCoh_push_of_isProper`, Stacks 08GK).

## Implementation notes

The order `E ⊗^L P` is that of GL26's Definition 5.1.  `f` proper is `IsProperHom`, `X`, `Y`
Noetherian is `IsNoetherianSpace` (Stacks 03EA); `IsRelativelyPerfect` and `IsQuasiPerfect` include
`E ∈ D_qc(Y)`.

The proof uses AxiomMath's `isPseudoCoherent_iff_isCoherent_homology` (Stacks 08IK),
`derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport` (Stacks 08GK),
`hasProperSupport_toSheaf_of_isProper`, `isFiniteTypeOnSite_of_isCoherentOnSite`,
`isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect`, `qcohDerived_derivedModulePushforward_obj`,
`qcohDerived_smallEtaleDerivedTensor` (Stacks 08F5), `exists_isLE_derivedModulePushforward_obj`,
`qcohDerived_of_isPerfect_derivedCategoryB`, `isIso_smallEtaleProjectionFormulaMap` (Stacks 08IN),
`qcohDerived_singleFunctor_structureModule`, `isLE_derivedModulePushforward_obj_of_isAffineHom`,
`isGE_obj_of_isRightDerivedFunctor_modulePushforward`,
`exists_isGE_smallEtaleDerivedTensor_of_isPerfect` and
`exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE`.

## References

* [GL26] Lemma 5.7, Proposition 3.12, Definition 5.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03EA, 08GK, 08IK, 08IN, 09J9.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DerivedCategoryB

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

open DCAG.Perfectness
open DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Pseudo-coherence and `D^b_Coh` -/

section Pushforward

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance 5000] modulePushforward_additive

end Pushforward

/-! ### Lemma 5.7 -/

/-- **The core of Lemma 5.7**: under its hypotheses, for every `P ∈ Perf(Y)`, `Rf_*(E ⊗^L P)` lies
in `D^b_qc(X)`, is pseudo-coherent, and satisfies condition (3) of Proposition 3.12
(`TensorPointBounded`). -/
theorem dbCoh_push_tensorObj_and_tensorPointBounded {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    {E : D B S hS Y} (hpc : AlgebraicSpace.IsPseudoCoherent Y E)
    (hE : RelativelyPerfect.IsRelativelyPerfect f E)
    {P : D B S hS Y} (hP : Perf Y P) :
    DbCoh X ((push f).obj (tensorObj E P)) ∧
      TensorPointBounded X ((push f).obj (tensorObj E P)) := by
  have hfqc : IsQuasiCompact B S hS f.hom := hf.2.1.2
  have hfqs : IsQuasiSeparated B S hS f.hom := isQuasiSeparated_of_isSeparated B S hS hf.1
  -- Step 1: `M = E ⊗^L P` is bounded and pseudo-coherent.
  have hEb : Dbqc Y E := dbqc_of_isRelativelyPerfect f hE
  have hPf := hasFiniteFlatDimension_of_perf hY.1 hP
  let bE : tensorObj P E ≅ tensorObj E P := ((tensorBraiding Y).app E).app P |>.symm
  have hMb : Dbqc Y (tensorObj E P) := Perfectness.dbqc_of_iso bE (hPf.2 E hEb)
  have hMpc : AlgebraicSpace.IsPseudoCoherent Y (tensorObj E P) :=
    isPseudoCoherent_of_iso bE
      (Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect (Z := Y) P E hP hpc)
  -- Step 2: `Rf_* M ∈ D^b_Coh(X)`.
  refine ⟨dbCoh_push_of_isProper f hX hf ⟨hMb, hMpc⟩, fun x ↦ ?_⟩
  -- Step 3: condition (3) of Proposition 3.12 for `Rf_* M`.
  have hA : Dbqc X ((push x.hom).obj (structureDerived x.space)) :=
    dbqc_push_representative_structureDerived hX.2.1 x
  let L := (pull f).obj ((push x.hom).obj (structureDerived x.space))
  have h1 : Dbqc Y (tensorObj E L) := hE.2 _ hA
  have h2 : Dbqc Y (tensorObj P (tensorObj E L)) := hPf.2 _ h1
  let e1 : tensorObj (tensorObj E P) L ≅ tensorObj P (tensorObj E L) :=
    ((tensor Y).flip.obj L).mapIso (((tensorBraiding Y).app E).app P) ≪≫
      (tensorAssoc E L).app P
  have h3 : Dbqc Y (tensorObj (tensorObj E P) L) := Perfectness.dbqc_of_iso e1.symm h2
  have h4 := dbqc_push_of_isQuasiCompact_of_isQuasiSeparated f hfqc hfqs hX.1 h3
  have := isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs (tensorObj E P) hMb.2 _
    hA.2
  exact Perfectness.dbqc_of_iso
      (asIso (smallEtaleProjectionFormulaMap B S hS f (tensorObj E P) _)).symm h4

/-- **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`): for a proper morphism `f : Y ⟶ X` of
Noetherian algebraic spaces and a pseudo-coherent `E ∈ D_qc(Y)`, if `E` is `f`-perfect then `E` is
`f`-quasi-perfect.  From GL26 Proposition 3.12, (3) ⇒ (1)
(`Perfectness.perf_of_tensorPointBounded`).

Source statement: "Let $f\colon Y\to X$ be a proper morphism of Noetherian algebraic spaces. Let
$E\in D_{\operatorname{qc}}(Y)$ be pseudocoherent. If $E$ is $f$-perfect, then $E$ is
$f$-quasi-perfect."  The statement is the printed one. -/
@[paper GL26 "lem:f_perf_implies_perf_preserved"]
theorem isQuasiPerfect_of_isRelativelyPerfect
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hY : IsNoetherianSpace Y) (hf : IsProperHom f) {E : D B S hS Y}
    (hpc : AlgebraicSpace.IsPseudoCoherent Y E) (hE : RelativelyPerfect.IsRelativelyPerfect f E) :
      IsQuasiPerfect f E := by
  refine ⟨hE.1, fun P hP ↦ ?_⟩
  obtain ⟨⟨hb, hpcM⟩, ht⟩ := dbCoh_push_tensorObj_and_tensorPointBounded
    f hX hY hf hpc hE hP
  exact Perfectness.perf_of_tensorPointBounded hX.1 hX.2.1 hb hpcM ht

end DCAG.BaseChange
