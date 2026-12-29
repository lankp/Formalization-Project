/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
import SchemeTheory.AlgebraicCurves.Models.GenusZeroConicModel
import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
import SchemeTheory.Varieties.ProjectiveCurve.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Equivalence
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.SingularityCategory
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.StructureSheaf

/-!
# The direct image of an arithmetic conic is a localization

Let `R = ℤ[√-3]` and let `f : Y ⟶ Spec R` be the conic `xy = 25z²`.  It is a proper morphism of
Noetherian algebraic spaces with `𝒪 ≅ Rf_*𝒪_Y`.  Its fibres are conics in the projective plane, so
they have dimension at most two, and the generic fibre is a projective line.  Hence $\mathbf{R}f_*$
identifies $D^b_{\mathrm{coh},Z}(\operatorname{Spec} R)$ with a Verdier quotient, for every closed
subset $Z$.

## Main results

* `DCAG.Examples.ArithmeticConic.fibreDimensionLE_two_conic`: the fibres have dimension at
  most `2`.
* `DCAG.Examples.ArithmeticConic.not_fibreDimensionLE_zero_conic`: not all fibres have
  dimension `0`.
* `DCAG.Examples.ArithmeticConic.isEquivalence_quotientPush_conic`: the functor
  $\Phi^Z_f$ is an equivalence for every closed subset $Z$.

### Hypotheses shown to hold together

* [Lan26m, Theorem 1.4]: a proper morphism of Noetherian algebraic spaces, not finite, with
  `𝒪 ≅ Rf_*𝒪` and fibres of dimension at most `2`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.DirectImageLocalization
open DCAG.Models DCAG.Models.GenusZero

universe u

namespace DCAG.Examples.ArithmeticConic

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u})

/-- `Spec ℤ[√-3]` lies in every big fppf site. -/
local notation "hR" => Space.contains_spec_of_countable B BaseRing

/-- A conic over a field has dimension at most two: it is a closed subscheme of the projective
plane. -/
theorem topologicalKrullDim_conicScheme_le_two {k : Type u} [Field k] (a : k) :
    topologicalKrullDim (conicScheme a) ≤ 2 := by
  have := PlaneCurveModel.isClosedImmersion_embedding _ (isHomogeneous_conicEquation a)
  refine (Topology.IsInducing.topologicalKrullDim_le (Scheme.Hom.isClosedEmbedding
    (PlaneCurveModel.embedding _ (isHomogeneous_conicEquation a))).isInducing).trans ?_
  exact (DCAG.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 3) (by lia)).le

/-- The conic `xy = az²` over a field, with `a ≠ 0`, is a projective line, so it has dimension
one. -/
theorem topologicalKrullDim_conicScheme {k : Type u} [Field k] {a : k} (ha : a ≠ 0) :
    topologicalKrullDim (conicScheme a) = 1 :=
  (IsHomeomorph.topologicalKrullDim_eq _ (paramIso ha).hom.homeomorph.isHomeomorph).symm.trans
    (topologicalKrullDim_projectiveSpace_one k)

/-- The fibre of the conic over a morphism `Spec k ⟶ Spec R` from the spectrum of a field, given by
`φ : R ⟶ k`, has the dimension of the conic with coefficient `φ(25)`. -/
theorem exists_dimension_pullback_conic_eq (r : Representative (base hR)) :
    ∃ φ : BaseRing.{u} →+* r.carrier,
      Spec.map (CommRingCat.ofHom φ) = (BigFppfOver.toScheme B _ hR).map r.value ∧
      dimension B _ hR (pullback (conic hR) r.hom).1 (pullback (conic hR) r.hom).2 =
        topologicalKrullDim (conicScheme (φ 25)) := by
  let t : r.siteObject B _ hR (base hR).1 ⟶ baseObject hR := r.value
  let φ : CommRingCat.of BaseRing.{u} ⟶ .of r.carrier :=
    Spec.preimage ((BigFppfOver.toScheme B _ hR).map t)
  have hφ : Spec.map φ = (BigFppfOver.toScheme B _ hR).map t := Spec.map_preimage _
  refine ⟨φ.hom, hφ, ?_⟩
  have hr : r.hom = schemeSpaceMap t := rfl
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B _ hR) :=
    preservesLimitsOfShape_walkingCospan_toScheme B _ hR
  have sq : IsPullback (schemeSpaceMap (pullback.fst (conicSiteHom hR) t))
      (schemeSpaceMap (pullback.snd (conicSiteHom hR) t)) (conic hR) r.hom :=
    IsPullback.of_map_of_faithful (ObjectProperty.ι _)
      ((IsPullback.of_hasPullback (conicSiteHom hR) t).map yoneda)
  obtain ⟨g, hg⟩ := exists_isPullback_conicMap φ.hom rfl
  have sq' := (IsPullback.of_hasPullback (conicSiteHom hR) t).map (BigFppfOver.toScheme B _ hR)
  let e : (BigFppfOver.toScheme B _ hR).obj (pullback (conicSiteHom hR) t) ≅
      conicScheme (φ.hom 25) := sq'.isoIsPullback _ _ (hφ ▸ hg)
  exact (dimension_eq_of_iso B _ hR _ _ ((ObjectProperty.ι _).mapIso sq.isoPullback)).symm.trans
    ((dimension_yoneda_eq_topologicalKrullDim B _ hR _).trans
      (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph))

/-- **The fibres of the conic have dimension at most two.** -/
theorem fibreDimensionLE_two_conic :
    FibreDimensionLE (conic hR) (isNoetherianSpace_base B).2.1 2 := fun x ↦ by
  obtain ⟨φ, -, h⟩ := exists_dimension_pullback_conic_eq B
    (Openness.residueRepresentative (isNoetherianSpace_base B).2.1 x)
  exact h.trans_le (topologicalKrullDim_conicScheme_le_two _)

/-- **Not all fibres of the conic have dimension zero**: the generic fibre is a projective line. -/
theorem not_fibreDimensionLE_zero_conic :
    ¬ FibreDimensionLE (conic hR) (isNoetherianSpace_base B).2.1 0 := fun h ↦ by
  let x : Pts (base hR) := (basePointsEquiv hR).symm ⟨⊥, Ideal.isPrime_bot⟩
  let r := Openness.residueRepresentative (isNoetherianSpace_base B).2.1 x
  obtain ⟨φ, hφ, hd⟩ := exists_dimension_pullback_conic_eq B r
  have hx : Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint r.carrier) =
      ⟨⊥, Ideal.isPrime_bot⟩ := by
    rw [hφ]
    exact (congrArg (basePointsEquiv hR) (Openness.residueRepresentative_represents _ x)).trans
      (Equiv.apply_symm_apply _ _)
  have h25 : φ 25 ≠ 0 := fun h0 ↦ by
    have h0' : φ 25 ∈ (IsLocalRing.closedPoint r.carrier).asIdeal := h0 ▸ Ideal.zero_mem _
    have hm : (25 : BaseRing.{u}) ∈
        (Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint r.carrier)).asIdeal := h0'
    rw [hx] at hm
    have h1 := congrArg (ULift.ringEquiv : BaseRing.{u} ≃+* ℤ√(-3)) (Ideal.mem_bot.1 hm)
    rw [map_ofNat, map_zero] at h1
    exact absurd (congrArg Zsqrtd.re h1) (by decide)
  have := h x
  rw [show dimension B _ hR _ _ = _ from hd, topologicalKrullDim_conicScheme h25] at this
  exact absurd this (by decide)

/-- **The direct image of the conic is a localization**: the hypotheses of [Lan26m, Theorem 1.4]
hold for it, so $\Phi^Z_f$ is an equivalence for every closed subset $Z$ of the base. -/
theorem isEquivalence_quotientPush_conic {Z : Set (Pts (base hR))} (hZ : IsClosed Z) :
    (quotientPush (conic hR) (isNoetherianSpace_base B) (isProperHom_conic B) hZ).IsEquivalence :=
  isEquivalence_quotientPush _ _ _ (isIso_structureUnit_conic B) (fibreDimensionLE_two_conic B) hZ

end DCAG.Examples.ArithmeticConic
