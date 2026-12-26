/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Coherent.FiniteSupport
import FourierMukai.AlgebraicSpace.Points.ClosedPoints
import FourierMukai.BaseChange.BoundedCoherent.Converse
import FourierMukai.Openness.ConeSupport
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionStructureSheafCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceClosedPoint
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedChow.StructureSheafPushforwardSingle
import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierDivisorSection
import StacksFrontier.AlgebraicGeometry.Spaces.NoetherianPoints
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedPerfectGenerator

/-!
# Perfect complexes supported at a closed point

## Main results

* `FourierMukai.AlgebraicSpace.exists_perf_supp_eq_singleton`: [Lan26k, Lemma 4.1 (1)], a closed
  point of a Noetherian algebraic space is the support of a perfect object.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04ZF, 0AEC, 0H1U.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.AlgebraicSpace

open FourierMukai.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X)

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
  have hne : Nonempty (points B S hS Z) := hr.2.2.2.2.1
  have hM : ¬ IsZero M := fun h ↦ by
    have := (fullyFaithfulModulePushforward B S hS i hrc).full
    have := (fullyFaithfulModulePushforward B S hS i hrc).faithful
    exact not_isZero_unit_of_nonempty_points B S hS Z' hne
      (IsZero.of_full_of_faithful_of_isZero (modulePushforward B S hS i) _ h)
  have hMc := isCoherent_structureSheafPushforward B S hS hX.2.2 i hrc
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  let K : D B S hS X :=
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M
  have hK₁ : K.IsGE 0 := inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj M).IsGE 0)
  have hK₂ : K.IsLE 0 := inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj M).IsLE 0)
  refine ⟨K, ⟨?_, ?_⟩, fun h ↦ hM ?_⟩
  · refine (dbCoh_iff_of_isNoetherian hZ hX _).2 ⟨⟨⟨0, fun j hj ↦ K.isZero_of_isGE 0 j hj⟩,
      ⟨0, fun j hj ↦ K.isZero_of_isLE 0 j hj⟩⟩, fun j ↦ ?_⟩
    by_cases hj : j = 0
    · subst hj
      exact (isCoherent.{u, u} B S hS X.1 X.2).prop_of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm hMc
    · exact (isCoherent.{u, u} B S hS X.1 X.2).prop_of_isZero
        (isZero_homology_singleFunctor_obj M hj)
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

end FourierMukai.AlgebraicSpace
