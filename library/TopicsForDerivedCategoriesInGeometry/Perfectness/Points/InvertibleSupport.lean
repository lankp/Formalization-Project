/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSupTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedChow.StructureSheafPushforwardSingle
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.IdealSheaf
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Twist
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.ConeSupport
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Points.DualSupport

/-!
# The support of an invertible complex and of a point

A complex on a Noetherian algebraic space that has a tensor inverse is supported everywhere, and the
direct image of the structure sheaf under a closed immersion whose image is one point `x` has the
support `{x}`.

## Main results

* `DCAG.AlgebraicSpace.supp_structureObj`: `Supp(𝒪_X) = |X|`.
* `DCAG.AlgebraicSpace.supp_eq_univ_of_tensorObj_iso`: the support of an invertible complex.
* `DCAG.AlgebraicSpace.supp_push_structureObj_eq_singleton`: the support of a point.

## Tags

support, invertible sheaf, skyscraper sheaf, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

open DCAG.Examples

open DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-- The support of the structure sheaf is everything. -/
theorem supp_structureObj (X : AlgebraicSpaces B S hS) : supp X (structureObj X) = Set.univ := by
  refine Set.eq_univ_of_univ_subset ((supportOfSheaf_structureSheafModule B S hS X).symm.le.trans
    (le_of_eq_of_le ?_ (Set.subset_iUnion _ (0 : ℤ))))
  exact supportOfSheaf_eq_of_iso B S hS X
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm

/-- A complex on a Noetherian algebraic space that has a tensor inverse is supported everywhere. -/
theorem supp_eq_univ_of_tensorObj_iso (hX : IsNoetherianSpace X) {M M' : D B S hS X}
    (e : tensorObj M M' ≅ structureObj X) : supp X M = Set.univ := by
  have hD {P : D B S hS X} (hP : Perf X P) : DminusCoh X P :=
    BaseChange.dminusCoh_of_isPseudoCoherent hX (Perfectness.perf_le_dqc P hP)
      (AlgebraicGeometry.RingedSite.isPseudoCoherent_of_isPerfect_general
        (smallEtaleRingedSite B S hS X.1 X.2) hP)
  have h := (supp_tensorObj_and_supAt_tensorObj hX.2.2 (hD (perf_of_tensorObj_iso e))
    (hD (perf_of_tensorObj_iso (((tensorBraiding X).app M').app M ≪≫ e)))).2.1
  rw [supp_eq_of_iso e, supp_structureObj] at h
  exact Set.eq_univ_of_univ_subset (h.le.trans Set.inter_subset_left)

/-- **The support of a point**: for a closed immersion `i : Z ⟶ X` whose image is the point `x`,
`Supp(Ri_*𝒪_Z) = {x}`. -/
theorem supp_push_structureObj_eq_singleton {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) {x : Pts X}
    (hx : Set.range (pointsMap B S hS Z.1 i.hom) = {x}) :
    supp X ((push i).obj (structureObj Z)) = {x} := by
  let e : (push i).obj (structureObj Z) ≅
      (DerivedCategory.singleFunctor _ 0).obj (structureSheafPushforward B S hS i) :=
    (Elliptic.singlePushIso i hi).app _
  rw [supp_eq_of_iso e]
  have h := (cohomologySupportedOn_iff_supp_subset X _ _).1
    (cohomologySupportedOn_single_structureSheafPushforward B S hS i hi)
  rw [hx] at h
  refine (Set.subset_singleton_iff_eq.1 h).resolve_left fun h0 ↦ ?_
  have hne : Nonempty (points B S hS Z.1) := by
    have : x ∈ Set.range (pointsMap B S hS Z.1 i.hom) := hx ▸ rfl
    exact ⟨this.choose⟩
  have hM : IsZero (structureSheafPushforward B S hS i) :=
    ((DerivedCategory.homologyFunctor _ 0).map_isZero (Openness.isZero_of_supp_eq_empty h0)).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
  have := (fullyFaithfulModulePushforward B S hS i hi).full
  have := (fullyFaithfulModulePushforward B S hS i hi).faithful
  exact not_isZero_unit_of_nonempty_points B S hS Z hne
    (IsZero.of_full_of_faithful_of_isZero (modulePushforward B S hS i) _ hM)

end DCAG.AlgebraicSpace
