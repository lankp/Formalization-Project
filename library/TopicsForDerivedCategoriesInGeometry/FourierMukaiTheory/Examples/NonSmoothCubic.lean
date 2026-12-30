/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.LiftedEtalePresentationCharts
public import Preliminaries.CommutativeAlgebra.CountableRing
public import SchemeTheory.AlgebraicCurves.InseparablePlaneCubic
public import SchemeTheory.CohomologyOfSchemes.ProjCoherentCohomologyFinite.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Composition
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.KernelSmooth

/-!
# A regular proper curve whose autoequivalences have no perfect kernels

Let `Y` be a scheme proper over a field `k`, and not smooth.  No kernel in `Dᵇ_coh(Y ×_k Y)` of an
autoequivalence of `Dᵇ_coh(Y)` is perfect; in particular the direct image of `𝒪_Y` along the
diagonal is not perfect.  The scheme `Y` can be regular: the plane cubic `y²z + x³ - tz³ = 0` over
`𝔽₃(t)` is regular and not smooth.

## Main definitions

* `DCAG.Examples.planeCubicHom`: the structure morphism of the plane cubic
  `y²z - x³ + az³ = 0`.

## Main results

* `DCAG.Examples.nonempty_transformOver_diagKernel_overFieldHom_iso`: the direct image of
  `𝒪_Y` along the diagonal is the kernel of the identity functor.
* `DCAG.Examples.not_perf_of_not_smooth`: the kernels are not perfect, for every proper
  scheme that is not smooth.
* `DCAG.Examples.isRegularSpace_and_not_isSmoothHom_and_not_perf`: the plane cubic
  `y²z + x³ - tz³ = 0` (`ex:nonperfect_kernels_are_needed`).
* `DCAG.Examples.isRegularSpace_and_not_isSmoothHom_and_not_perf_planeCubic`: the plane
  cubic of [Stacks, Tag 0CD1].

## References

* [GL26b, Example 1.2]
* [Kol11] J. Kollár, *Simultaneous normalization and algebra husks*, Asian J. Math. 15 (2011),
  no. 3, 437–450, Remark 16.
* [Stacks Project, Tag 0CD1](https://stacks.math.columbia.edu/tag/0CD1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)
open DCAG.AlgebraicSpace
open DCAG.Curves.InseparableGenus DCAG.AlgebraicGeometry.ProjPolyChart

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] MvPolynomial.gradedAlgebra

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Proper schemes over a field -/

section OverField

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)
  {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]

/-- The structure morphism is a proper morphism of algebraic spaces. -/
theorem isProperHom_overFieldHom : IsProperHom (overFieldHom hS hk σ f) :=
  (Elliptic.isProper_yoneda_map_iff (overFieldSiteHom hS hk σ f)).2 (inferInstanceAs (IsProper f))

/-- The structure morphism is a flat morphism of algebraic spaces. -/
theorem isFlatHom_overFieldHom : IsFlatHom (overFieldHom hS hk σ f) :=
  holdsOnEveryEtaleChart_yoneda_map B S hS AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget
    (overFieldSiteHom hS hk σ f) (inferInstanceAs (Flat f))

/-- The structure morphism is smooth as a morphism of algebraic spaces if and only if `Y` is smooth
over `k`. -/
theorem isSmoothHom_overFieldHom_iff : IsSmoothHom (overFieldHom hS hk σ f) ↔ Smooth f :=
  holdsOnEveryEtaleChart_yoneda_map_iff B S hS Smooth.isEtaleLocalOnSourceAndTarget
    (overFieldSiteHom hS hk σ f)

/-- A regular scheme is a regular algebraic space. -/
theorem isRegularSpace_overFieldObject (h : IsRegular Y) :
    IsRegularSpace (yonedaSpace B S hS (overFieldObject hS hk σ f)) :=
  hasEtaleLocalProperty_of_representable B S hS _ _ _ (Iso.refl _) h

/-- **Example 1.2** (`ex:nonperfect_kernels_are_needed`), the kernel of the identity functor: for a
scheme `Y` proper over a field `k`, the integral transform with kernel the direct image of `𝒪_Y`
along the diagonal of `Y ×_k Y` is isomorphic to the identity functor of `D_qc(Y)`.

Source statement: For example, the pushforward of $\mathcal{O}_Y$ along the diagonal, i.e. the
kernel of the identity functor, is not perfect.

This is [GL26, Lemma 2.25]
(`DCAG.IntegralTransform.nonempty_transformOver_diagKernel_iso`).  That it is not perfect
when `Y` is not smooth is `not_perf_of_not_smooth`. -/
@[paper GL26b "ex:nonperfect_kernels_are_needed" "the kernel of the identity functor"]
theorem nonempty_transformOver_diagKernel_overFieldHom_iso :
    Nonempty ((Dqc _).ι ⋙ IntegralTransform.transformOver (overFieldHom hS hk σ f)
        (overFieldHom hS hk σ f) (IntegralTransform.diagKernel (overFieldHom hS hk σ f)) ≅
      (Dqc _).ι) :=
  IntegralTransform.nonempty_transformOver_diagKernel_iso _ (isProperHom_overFieldHom hk σ f)

/-- **Example 1.2** (`ex:nonperfect_kernels_are_needed`), the claim for every scheme.  Let `Y` be a
scheme proper over a field `k`, and not smooth.  If `E ∈ Dᵇ_coh(Y ×_k Y)` defines an autoequivalence
of `Dᵇ_coh(Y)`, then `E` is not perfect; and the direct image of `𝒪_Y` along the diagonal, the
kernel of the identity functor, is not perfect.

Source statement: Consider any regular scheme $Y$ proper over a field $k$ that is not smooth (i.e.
not geometrically regular).  [...]  By Proposition 5.10, any autoequivalence of the form $\Phi_E$ on
$D^b_{\operatorname{coh}}(Y)$ with $E\in D^b_{\operatorname{coh}}(Y\times_kY)$ satisfies
$E\not\in \operatorname{Perf}(Y\times_kY)$.  For example, the pushforward of $\mathcal{O}_Y$ along
the diagonal, i.e. the kernel of the identity functor, is not perfect.

The statement does not need `Y` regular. -/
@[paper GL26b "ex:nonperfect_kernels_are_needed" "every proper scheme that is not smooth"]
theorem not_perf_of_not_smooth (hf : ¬ Smooth f) :
    (∀ E, Invariance.IsFourierMukaiKernel (overFieldHom hS hk σ f) (overFieldHom hS hk σ f) E →
      ¬ Perf _ E) ∧ ¬ Perf _ (IntegralTransform.diagKernel (overFieldHom hS hk σ f)) := by
  have hT : IsNoetherianSpace (AlgebraicSpace.fieldSpace hS hk σ) :=
    isNoetherianSpace_fieldSpace
  have hsm := (isSmoothHom_overFieldHom_iff (hS := hS) hk σ f).not.2 hf
  have key E (hE : Invariance.IsFourierMukaiKernel _ _ E) :=
    Invariance.not_perf_of_not_isSmoothHom hT (isProperHom_overFieldHom hk σ f)
      (isFlatHom_overFieldHom hk σ f) hsm hE
  exact ⟨key, key _ (.diagKernel hT (isProperHom_overFieldHom hk σ f))⟩

end OverField

/-! ### The plane cubics -/

section PlaneCubic

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The structure morphism of the plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` over `k`.  An
abbreviation, so that the properties of the composite apply. -/
abbrev planeCubicHom (a : k) : planeCubicCurve k a ⟶ Spec (.of k) :=
  planeCubicEmbedding k a ≫ projToSpecCoeff k 2

/-- The plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` is proper over `k`. -/
instance isProper_planeCubicHom (a : k) : IsProper (planeCubicHom a) := by
  have := DCAG.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 2
  infer_instance

/-- The plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0` is proper over `k`. -/
instance isProper_negPlaneCubicHom (t : k) : IsProper (negPlaneCubicHom t) := by
  have := DCAG.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 2
  infer_instance

/-- Let `k` have characteristic `3`, let `a ∈ k` not be a cube, and let `Y` be the plane cubic
`y²z - x³ + az³ = 0` of [Stacks, Tag 0CD1].  Then `Y` is proper over `k`, regular and not smooth; no
`E ∈ Dᵇ_coh(Y ×_k Y)` defining an autoequivalence of `Dᵇ_coh(Y)` is perfect; and the direct image of
`𝒪_Y` along the diagonal is not perfect. -/
theorem isRegularSpace_and_not_isSmoothHom_and_not_perf_planeCubic [CharP k 3] (a : k)
    (ha : ∀ b : k, b ^ 3 ≠ a) :
    let f := overFieldHom hS hk σ (planeCubicHom a)
    IsProperHom f ∧
      IsRegularSpace (yonedaSpace B S hS (overFieldObject hS hk σ (planeCubicHom a))) ∧
      ¬ IsSmoothHom f ∧
      (∀ E, Invariance.IsFourierMukaiKernel f f E → ¬ Perf _ E) ∧
      ¬ Perf _ (IntegralTransform.diagKernel f) :=
  have : ExpChar k 3 := .prime Nat.prime_three
  ⟨isProperHom_overFieldHom hk σ _,
    isRegularSpace_overFieldObject hk σ _ (isRegular_planeCubicCurve k a ha),
    (isSmoothHom_overFieldHom_iff hk σ _).not.2 (not_smooth_planeCubicCurve k a),
    not_perf_of_not_smooth hk σ _ (not_smooth_planeCubicCurve k a)⟩

end PlaneCubic

/-- The element `t` of `𝔽₃(t)` is not a cube. -/
theorem RatFuncThree.pow_three_ne_t (b : RatFuncThree.{u}) : b ^ 3 ≠ RatFuncThree.t := fun h ↦
  zmodThree_ratFuncX_not_cube b.down (congrArg ULift.down h)

/-- **Example 1.2** (`ex:nonperfect_kernels_are_needed`).  Let `k = 𝔽₃(t)`, and let `Y` be the plane
cubic `y²z + x³ - tz³ = 0` over `k`.  Then `Y` is proper over `k`, regular and not smooth; no
`E ∈ Dᵇ_coh(Y ×_k Y)` defining an autoequivalence of `Dᵇ_coh(Y)` is perfect; and the direct image of
`𝒪_Y` along the diagonal, the kernel of the identity functor, is not perfect.

Source statement: Consider any regular scheme $Y$ proper over a field $k$ that is not smooth (i.e.
not geometrically regular).  For instance, let $k:= \mathbb{F}_3 (t)$ be the rational function field
in one variable, and let $Y$ be the projective plane curve over $k$ given by the equation
$y^2 z + x^3 - t z^3 = 0$ [Kol11, Remark 16].  By Proposition 5.10, any autoequivalence of the form
$\Phi_E$ on $D^b_{\operatorname{coh}}(Y)$ with $E\in D^b_{\operatorname{coh}}(Y\times_kY)$ satisfies
$E\not\in \operatorname{Perf}(Y\times_kY)$.  For example, the pushforward of $\mathcal{O}_Y$ along
the diagonal, i.e. the kernel of the identity functor, is not perfect.

The claim for every proper `Y` that is not smooth is `not_perf_of_not_smooth`.  The curve is
isomorphic to the one of [Stacks, Tag 0CD1] with `a = -t` by `x ↦ -x`
(`DCAG.Curves.InseparableGenus.negPlaneCubicCurveIso`). -/
@[paper GL26b "ex:nonperfect_kernels_are_needed"]
theorem isRegularSpace_and_not_isSmoothHom_and_not_perf
    (σ : Spec (.of RatFuncThree.{u}) ⟶ S) :
    haveI hk := Space.contains_spec_of_countable B RatFuncThree.{u}
    let f := overFieldHom hS hk σ (negPlaneCubicHom RatFuncThree.t)
    IsProperHom f ∧
      IsRegularSpace (yonedaSpace B S hS
        (overFieldObject hS hk σ (negPlaneCubicHom RatFuncThree.t))) ∧
      ¬ IsSmoothHom f ∧
      (∀ E, Invariance.IsFourierMukaiKernel f f E → ¬ Perf _ E) ∧
      ¬ Perf _ (IntegralTransform.diagKernel f) :=
  have hk := Space.contains_spec_of_countable B RatFuncThree.{u}
  have : ExpChar RatFuncThree.{u} 3 := .prime Nat.prime_three
  ⟨isProperHom_overFieldHom hk σ _,
    isRegularSpace_overFieldObject hk σ _
      (isRegular_negPlaneCubicCurve _ _ RatFuncThree.pow_three_ne_t),
    (isSmoothHom_overFieldHom_iff hk σ _).not.2 (not_smooth_negPlaneCubicCurve _ _),
    not_perf_of_not_smooth hk σ _ (not_smooth_negPlaneCubicCurve _ _)⟩

end DCAG.Examples
