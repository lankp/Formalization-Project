/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import SchemeTheory.AlgebraicCurves.InseparablePlaneCubic
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.GenericFlatness
public import SchemeTheory.PropertiesOfSchemes.RegularBaseChange

/-!
# The regular plane cubic after an inseparable field extension

Let `k` be a field of characteristic `3`, `a ∈ k`, and `L` an extension of `k` in which `a` is a
cube.  The base change to `L` of the plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` is not regular
([Kol11, Remark 16]).  The same holds for the plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0`.

## Main results

* `DCAG.Curves.InseparableGenus.not_isRegular_of_isPullback_planeCubicCurve`,
  `DCAG.Curves.InseparableGenus.not_isRegular_of_isPullback_negPlaneCubicCurve`: the statements
  above, for every model of the base change.

## References

* [Kol11] J. Kollár, *Simultaneous normalization and algebra husks*, Asian J. Math. 15 (2011),
  no. 3, 437–450, Remark 16.
* [Stacks Project, Tag 0CD1](https://stacks.math.columbia.edu/tag/0CD1)
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open DCAG.ProjectiveChart DCAG.AlgebraicGeometry.ProjPolyChart

universe u

namespace DCAG.Curves.InseparableGenus

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] [CharP k 3] {L : Type u} [Field L] [Algebra k L]

omit [CharP k 3] in
/-- The affine curve `x² = y³ - a`, as an open subscheme of the plane cubic
`T₁²T₀ - T₂³ + aT₀³ = 0`. -/
theorem exists_isOpenImmersion_planeCubicChart (a : k) :
    ∃ g : Spec (.of (planeCubicChart k a)) ⟶ planeCubicCurve k a, IsOpenImmersion g ∧
      g ≫ planeCubicEmbedding k a ≫ projToSpecCoeff k 2 =
        Spec.map (CommRingCat.ofHom (algebraMap k (planeCubicChart k a))) := by
  let i := planeCubicEmbedding k a
  have hU := isAffineOpen_subschemeChart i 0
  let e := (planeCubicChartEquiv k a).toCommRingCatIso
  refine ⟨Spec.map e.inv ≫ hU.fromSpec, inferInstance, ?_⟩
  have hc : (Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ projToSpecCoeff k 2).appLE ⊤ _ le_top ≫ e.inv =
      CommRingCat.ofHom (algebraMap k (planeCubicChart k a)) := by
    ext r
    refine (planeCubicChartEquiv k a).symm_apply_eq.2 ?_
    exact (chartPresentation_C i 0 r).symm
  rw [Category.assoc, ← (isAffineOpen_top _).SpecMap_appLE_fromSpec (i ≫ projToSpecCoeff k 2) hU
    le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp,
    Category.assoc, hc]

/-- Let `k` be a field of characteristic `3` and `L` an extension of `k` in which `a = b³`.  The
base change to `L` of the plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` is not regular. -/
theorem not_isRegular_of_isPullback_planeCubicCurve (a : k) {b : L}
    (hb : b ^ 3 = algebraMap k L a) {X : Scheme.{u}} {p : X ⟶ planeCubicCurve k a}
    {f : X ⟶ Spec (.of L)} (sq : IsPullback p f (planeCubicEmbedding k a ≫ projToSpecCoeff k 2)
      (Spec.map (CommRingCat.ofHom (algebraMap k L)))) : ¬ IsRegular X := by
  intro h
  obtain ⟨g, _, hg⟩ := exists_isOpenImmersion_planeCubicChart k a
  have := h.isRegularRing_tensorProduct hg sq
  exact not_isRegularLocalRing_planeCubicSingularPoint k a hb inferInstance

/-- Let `k` be a field of characteristic `3` and `L` an extension of `k` in which `t = b³`.  The
base change to `L` of the plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0` is not regular. -/
theorem not_isRegular_of_isPullback_negPlaneCubicCurve (t : k) {b : L}
    (hb : b ^ 3 = algebraMap k L t) {X : Scheme.{u}} {p : X ⟶ negPlaneCubicCurve k t}
    {f : X ⟶ Spec (.of L)} (sq : IsPullback p f (negPlaneCubicEmbedding k t ≫ projToSpecCoeff k 2)
      (Spec.map (CommRingCat.ofHom (algebraMap k L)))) : ¬ IsRegular X :=
  not_isRegular_of_isPullback_planeCubicCurve k (-t) (b := -b)
    (by rw [Odd.neg_pow (by decide), hb, map_neg])
    (sq.of_iso (snd' := f) (Iso.refl _) (negPlaneCubicCurveIso k t) (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm (by simp)
      (by simpa using (negPlaneCubicCurveIso_hom_comp k t).symm) (by simp))

end DCAG.Curves.InseparableGenus
