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
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectEtaleLocalSliceRestriction

/-!
# GL26 Lemma 3.5: perfectness on an étale presentation

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §3.

## Main definitions

* `DCAG.Perfectness.IsEtalePresentation`: an étale presentation of `X` (GL26 §2.2,
  `sec:prelim_stacks_notions`): an étale, finitely presented, surjective morphism `s : U ⟶ X` from
  a scheme, i.e. from an algebraic space isomorphic to the representable space of an object of the
  big fppf site.

## Main results

* `DCAG.Perfectness.exists_isEtalePresentation`: a quasi-compact quasi-separated algebraic
  space has an étale presentation from an affine scheme (Stacks 03H6 for the affine étale
  surjective chart, 073B for quasi-compactness and quasi-separatedness of the chart).
* `DCAG.Perfectness.perf_of_perf_pull_of_etale_surjective`: Lemma 3.5
  (`lem:perf_pullback_characterize`): second claim ("Moreover"): for any algebraic space `X`, any
  étale surjective morphism `s : U ⟶ X` of algebraic spaces and any `E ∈ D(X)`, if `Ls^*E` is
  perfect, then `E` is perfect.
* `DCAG.Perfectness.perf_iff_exists_isEtalePresentation_perf_pull`: Lemma 3.5
  (`lem:perf_pullback_characterize`): for `X` quasi-compact and quasi-separated, `E ∈ D(X)` is
  perfect iff there is an étale presentation `s : U ⟶ X` with `Ls^*E` perfect in `D(U)`.
* `DCAG.Perfectness.perf_iff_forall_isEtalePresentation_perf_pull`: Lemma 3.5
  (`lem:perf_pullback_characterize`): the "for every" form: for `X` quasi-compact and
  quasi-separated, `E ∈ D(X)` is perfect iff `Ls^*E` is perfect for every étale presentation `s :
  U ⟶ X`.

## Implementation notes

The proof uses AxiomMath's `isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`
(Stacks 03H6), `presheafSurjective_iff_isSurjective_yoneda`,
`isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme` (Stacks 03JX) and
`smallEtaleDerivedModulePullbackIsoEtale`.

### Formal statements

* `D(X)` is `D B S hS X`
  (`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Categories.lean`),
  `Perf` AxiomMath's
  perfectness on the small étale ringed site (Stacks 08G5), `Ls^*` is `pull s`.  `D(U)` for the
  scheme `U` is `D(𝒪_U)` on the small étale site of the representable space `U`, which is the site
  GL26 uses for spaces.
* "From a scheme" is: `U` is isomorphic to the representable algebraic space `yonedaSpace T` of
  an object `T` of the big fppf site.  "Finitely presented" is AxiomMath's
  `IsFinitePresentation` (locally of finite presentation, quasi-compact, quasi-separated,
  Stacks 06G4/03XF).

The proofs use AxiomMath's `AlgebraicGeometry.Space.isPerfect_of_isEtaleCovering`,
`AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`,
`AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source`.

## References

* [GL26] Lemma 3.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03H6, 03ME, 06G4, 073B, 08G5, 08H6.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An **étale presentation** of `X` (GL26 §2.2, `sec:prelim_stacks_notions`): an étale, finitely
presented, surjective morphism `s : U ⟶ X` from a scheme, i.e. from an algebraic space isomorphic
to the representable space of an object of the big fppf site. -/
structure IsEtalePresentation {U X : AlgebraicSpaces B S hS} (s : U ⟶ X) : Prop where
  /-- The source is a scheme. -/
  isScheme : ∃ T : BigFppfOver B S hS, Nonempty (U ≅ yonedaSpace B S hS T)
  /-- `s` is étale. -/
  etale : IsEtale B S hS s.hom
  /-- `s` is of finite presentation. -/
  finitePresentation : IsFinitePresentation B S hS s.hom
  /-- `s` is surjective (on points, Stacks 03ME). -/
  surjective : IsSurjective B S hS s.hom

/-- **A quasi-compact quasi-separated algebraic space has an étale presentation from an affine
scheme** (Stacks 03H6 for the affine étale surjective chart, 073B for quasi-compactness and
quasi-separatedness of the chart). -/
theorem exists_isEtalePresentation
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) :
    ∃ (T : BigFppfOver B S hS) (s : yonedaSpace B S hS T ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ IsEtalePresentation s := by
  obtain ⟨T, c, haff, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hXqc
  let s : yonedaSpace B S hS T ⟶ X := ObjectProperty.homMk c
  have hTc : CompactSpace ((BigFppfOver.toScheme B S hS).obj T) := inferInstance
  have hTqc : IsQuasiCompactSpace B S hS (yoneda.obj T) := isQuasiCompactSpace_yoneda_obj B S hS hTc
  have hTqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj T) :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj T)
      ⟨T, inferInstance, ⟨Functor.representableByEquiv.symm (Iso.refl _)⟩⟩
  refine ⟨T, s, haff, ⟨⟨T, ⟨Iso.refl _⟩⟩, het, ⟨isLocallyOfFinitePresentation_of_isEtale B S hS het,
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) X.2
      hXqs hTqc c,
      (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS)
      (isAlgebraicSpace_yoneda B S hS T) hTqs c⟩, ?_⟩⟩
  exact (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 T c).1 hsurj

/-- **Lemma 3.5** (`lem:perf_pullback_characterize`), second claim ("Moreover"): for any algebraic
space `X`, any étale surjective morphism `s : U ⟶ X` and any `E ∈ D(X)`, if `Ls^*E` is perfect then
`E` is perfect.  It contains the converse half of the first claim.  The proof uses
AxiomMath's `isPerfect_of_isEtaleCovering` (Stacks 08G5, 04LX).

Source statement: Moreover, for any algebraic space $X$, any \'{e}tale surjective morphism $s\colon
U \to X$ of algebraic spaces and any $E\in D(X)$, if $\mathbf{L}s^\ast E$ is perfect in $D(U)$, then
$E$ is perfect. -/
@[paper GL26 "lem:perf_pullback_characterize" "(second claim)"]
theorem perf_of_perf_pull_of_etale_surjective {U X : AlgebraicSpaces B S hS} (s : U ⟶ X)
    (hs : IsEtale B S hS s.hom) (hsurj : IsSurjective B S hS s.hom) (E : D B S hS X)
    (h : AlgebraicSpace.Perf U ((pull s).obj E)) : AlgebraicSpace.Perf X E := by
  have hcov : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ s.hom) :=
    ⟨X.2, fun _ ↦ U.2, fun _ ↦ hs, by rw [Set.iUnion_const, Set.range_eq_univ]; exact hsurj⟩
  exact AlgebraicGeometry.Space.isPerfect_of_isEtaleCovering B S hS (fun _ : Unit ↦ U) (fun _ ↦ s)
    hcov E fun _ ↦
    RingedSite.IsPerfect.of_iso _ h ((smallEtaleDerivedModulePullbackIsoEtale B S hS s hs).app E)

/-- **Lemma 3.5** (`lem:perf_pullback_characterize`): for `X` quasi-compact and quasi-separated,
`E ∈ D(X)` is perfect iff there is an étale presentation `s : U ⟶ X` with `Ls^*E` perfect in
`D(U)`.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. Then $E\in D(X)$ is
perfect if, and only if, there exists an \'{e}tale presentation $s\colon U \to X$ such that
$\mathbf{L}s^\ast E$ is perfect in $D(U)$. -/
@[paper GL26 "lem:perf_pullback_characterize" "(first claim)"]
theorem perf_iff_exists_isEtalePresentation_perf_pull
    {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E : D B S hS X) :
    Perf X E ↔ ∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
      IsEtalePresentation s ∧ Perf U ((pull s).obj E) := by
  refine ⟨fun h ↦ ?_, fun ⟨U, s, hs, h⟩ ↦
    perf_of_perf_pull_of_etale_surjective s hs.etale hs.surjective E h⟩
  obtain ⟨T, s, -, hs⟩ := exists_isEtalePresentation X hXqc hXqs
  exact ⟨_, s, hs, AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback s E h⟩

/-- **Lemma 3.5** (`lem:perf_pullback_characterize`), the "for every" form: for `X`
quasi-compact and quasi-separated, `E ∈ D(X)` is perfect iff `Ls^*E` is perfect for every étale
presentation `s : U ⟶ X`. -/
theorem perf_iff_forall_isEtalePresentation_perf_pull
    {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E : D B S hS X) :
    Perf X E ↔ ∀ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
      IsEtalePresentation s → Perf U ((pull s).obj E) := by
  refine ⟨fun h U s _ ↦ AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback s E h,
    fun h ↦ ?_⟩
  obtain ⟨T, s, -, hs⟩ := exists_isEtalePresentation X hXqc hXqs
  exact perf_of_perf_pull_of_etale_surjective s hs.etale hs.surjective E (h _ s hs)

end DCAG.Perfectness
