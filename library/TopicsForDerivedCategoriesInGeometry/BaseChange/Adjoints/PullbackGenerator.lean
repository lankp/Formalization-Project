/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.FiniteLocallyFreeBiproduct
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.PullbackPushforward
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.GeneratorBoundedBelow
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.Preservation
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.NonVacuity

/-!
# Pulled-back compact generators of `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), proof of
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`): "since `g'` is quasi-affine,
`L(g')^*P` is a compact generator of `D_qc(X')` by Lemma A.7 (`lem:pullback_compact_generator`)".

## Main results

* `isCompactGeneratorQc_pullQc`: `Lf^*P` is a compact generator of `D_qc(Y)` for `f` quasi-affine
  and `P` a compact generator of `D_qc(X)`, in the language of `IsCompactGeneratorQc`.  It is the
  case `W = |X|` of Lemma A.7
  (`AlgebraicSpace.isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom`), which treats
  the objects supported in a closed subset `W` with quasi-compact complement.

## Implementation notes

The proof uses Lemma A.7, `AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn` (the triangulated-subcategory
instances), `AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect` (compact = perfect),
`AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback` (Stacks 08H6).  Non-vacuity:
`IsCompactGeneratorQc` is inhabited (`RelativelyQuasiPerfect.exists_isCompactGeneratorQc`);
quasi-affine morphisms include the identity
(`FourierMukaiTheory/Examples/BaseChange/RelativeDual.lean`).

## References

* [GL26] Lemmas 5.13, 9.2 and A.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08H6, 09M8.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DCAG.WeakApproximability

namespace DCAG.BaseChange

universe u

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] pointTopology

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Pulled-back compact generators** (GL26 Lemma A.7 at `W = |X|`): for `f : Y ⟶ X` quasi-affine
between quasi-compact quasi-separated algebraic spaces, `Lf^*P` is a compact generator of `D_qc(Y)`
(`IsCompactGeneratorQc`) whenever `P` is one of `D_qc(X)`.  The compact objects are the perfect
ones, and `Lf^*` preserves these; `Lf^*P` generates by
`AlgebraicSpace.isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom` at `W = |X|`,
where `D_{qc,|X|}(X) = D_qc(X)`. -/
theorem isCompactGeneratorQc_pullQc {Y X : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (f : Y ⟶ X) (hf : AlgebraicSpace.IsQuasiAffineHom f)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hP : IsCompactGeneratorQc P) :
    IsCompactGeneratorQc ((pullQc f).obj P) := by
  have hTc : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  let G : DqcZ X Set.univ := ⟨P, fun _ ↦ Set.subset_univ _⟩
  have hPp : Perf X (qcObj P) := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs
    P).1 hP.1
  have hGc : IsCompactObject.{u} G :=
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported X hXqc hXqs Set.univ
      isClosed_univ hTc G).2 hPp
  have hGg : IsZeroDetecting G :=
    isZeroDetecting_of_detects X Set.univ G fun E _ ↦ hP.2 E.obj E.property
  obtain ⟨-, hgen⟩ :=
    AlgebraicSpace.isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom
    hYqc hYqs hXqc hXqs f hf Set.univ isClosed_univ hTc G hGc hGg
  refine ⟨(AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hYqc hYqs _).2
    (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback f _ hPp), fun E hE horth ↦
    ?_⟩
  let T := pointsMap B S hS Y.1 f.hom ⁻¹' (Set.univ : Set (points B S hS X.1))
  let E' : DqcZ Y T :=
    ⟨⟨E, hE⟩, (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset Y T E).2 (by simp [T])⟩
  let F := ιZ Y T
  have hz : IsZero E' := hgen fun n g ↦ by
    apply F.map_injective
    rw [Functor.map_zero, ← cancel_epi ((F.commShiftIso n).inv.app _), comp_zero]
    exact horth n _
  exact F.map_isZero hz

end DCAG.BaseChange
