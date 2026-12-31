/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceClosedPoint
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.SingleModule
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.FiniteSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedChow.StructureSheafPushforwardSingle
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedPerfectGenerator
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded

/-!
# Perfect complexes supported at a closed point

On a Noetherian algebraic space every closed point is the support of a perfect complex.

## Main results

* `DCAG.AlgebraicSpace.exists_perf_supp_eq_singleton`: [Lan26k, Lemma 4.1 (1)], a closed
  point of a Noetherian algebraic space is the support of a perfect object.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04ZF, 0AEC, 0H1U.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)

/-- For a closed immersion `i : Z ⟶ X` with `|Z|` nonempty, `i_*𝒪_Z` is not zero. -/
private lemma not_isZero_structureSheafPushforward {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (hne : Nonempty (points B S hS Z.1)) :
    ¬ IsZero (structureSheafPushforward B S hS i) := fun h ↦ by
  have := (fullyFaithfulModulePushforward B S hS i hi).full
  have := (fullyFaithfulModulePushforward B S hS i hi).faithful
  exact not_isZero_unit_of_nonempty_points B S hS Z hne
    (IsZero.of_full_of_faithful_of_isZero (modulePushforward B S hS i) _ h)

include hX

/-- For a closed point `x` of a Noetherian algebraic space there is a nonzero object of
`D^b_{coh}(X)` supported on `{x}`: the direct image of the structure sheaf of the residual space at
`x`, whose inclusion is a closed immersion (AxiomMath's Stacks 0H1U). -/
theorem exists_dbCohSupported_singleton_not_isZero {x : Pts X} (hx : IsClosedPt x) :
    ∃ E : D B S hS X, DbCohSupported X {x} E ∧ ¬ IsZero E := by
  obtain ⟨Z, r, hr, hrc⟩ :=
    (isClosed_singleton_iff_exists_isResidualSpaceAt_isClosedImmersion B S hS X.2 hX.2.2 x).1 hx
  let Z' : AlgebraicSpaces B S hS := ⟨Z, hr.1⟩
  let i : Z' ⟶ X := ObjectProperty.homMk r
  let M := structureSheafPushforward B S hS i
  have hM : ¬ IsZero M := not_isZero_structureSheafPushforward i hrc hr.2.2.2.2.1
  have hMc := isCoherent_structureSheafPushforward B S hS hX.2.2 i hrc
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  let K : D B S hS X :=
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M
  refine ⟨K, ⟨?_, ?_⟩, fun h ↦ hM ?_⟩
  · exact (dbCoh_iff_of_isNoetherian hX _).2 (dbCohC_singleFunctor_obj hMc)
  · have := cohomologySupportedOn_single_structureSheafPushforward B S hS i hrc
    have hR : Set.range (pointsMap B S hS Z'.1 i.hom) = {x} :=
      range_pointsMap_of_isResidualSpaceAt B S hS r hr
    exact (cohomologySupportedOn_iff_supp_subset X {x} K).1 (hR ▸ this)
  · exact ((DerivedCategory.homologyFunctor _ 0).map_isZero h).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm

/-- **Lemma 4.1** (`lem:point_perfect`), the existence.  For every closed point `x` of a Noetherian
algebraic space `X` there is a perfect object `P` with `Supp(P) = {x}`.

Source statement: Let $X$ be a Noetherian algebraic space.  For every closed point $x\in|X|$, there
exists $P_x\in\operatorname{Perf}(X)$ such that $\operatorname{Supp}(P_x)=\{x\}$.

`P` is the perfect generator of `D_{qc,{x}}(X)` of AxiomMath's Stacks 0AEC. -/
@[paper Lan26k "lem:point_perfect" "(1)"]
theorem exists_perf_supp_eq_singleton {x : Pts X} (hx : IsClosedPt x) :
    ∃ P : D B S hS X, Perf X P ∧ supp X P = {x} := by
  have : TopologicalSpace.NoetherianSpace (Pts X) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  obtain ⟨P, hP, -, hPs, hgen⟩ := exists_isPerfect_generator_of_supported B S hS X hX.1 hX.2.1
    {x} hx (TopologicalSpace.NoetherianSpace.isCompact _)
  obtain ⟨E, hE, hE0⟩ := exists_dbCohSupported_singleton_not_isZero hX hx
  refine ⟨P, hP, ?_⟩
  have hsub := (cohomologySupportedOn_iff_supp_subset X {x} P).1 hPs
  refine hsub.antisymm (Set.singleton_subset_iff.2 ?_)
  have hPne : supp X P ≠ ∅ := fun h ↦ hE0 ((hgen ⟨E, hE.1.1.2⟩
    ((cohomologySupportedOn_iff_supp_subset X {x} E).2 hE.2)).2 fun n g ↦
    ((shiftFunctor _ n).map_isZero (Openness.isZero_of_supp_eq_empty h)).eq_of_src _ _)
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hPne
  exact hsub hy ▸ hy

end DCAG.AlgebraicSpace
