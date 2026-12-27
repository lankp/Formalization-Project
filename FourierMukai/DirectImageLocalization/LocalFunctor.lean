/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Localization.Defs
public import FourierMukai.DirectImageLocalization.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageStalkStrictHenselization
import FourierMukai.AlgebraicSpace.Localization.Counit
import FourierMukai.AlgebraicSpace.Noetherian
import StacksFrontier.AlgebraicGeometry.Spaces.CohenMacaulay.Source
import StacksFrontier.AlgebraicGeometry.Spaces.StrictHenselizationClosedPointStalk

/-!
# The functor `Φ^T_f` over the local rings

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and `x` a geometric point of
`X`.  The étale local ring `𝒪_{X,x}` is Noetherian and `Spec 𝒪_{X,x} ⟶ X` is flat, so the
projection `Y ×_X Spec 𝒪_{X,x} ⟶ Spec 𝒪_{X,x}` is a proper morphism of Noetherian algebraic
spaces.  Hence the functor `Φ^T` is defined for it and the closed point.  If `X` is a scheme, the
same holds for the local ring `𝒪_{X,p}`.

AxiomMath's `AlgebraicGeometry.Space.strictHenselizationSpace X x` is `Spec 𝒪_{X,x}`, and
`AlgebraicGeometry.Space.strictHenselizationSpaceHom X x` its morphism to `X`.

## Main definitions

* `FourierMukai.DirectImageLocalization.quotientPushEtaleLocal`: the functor for `𝒪_{X,x}`.
* `FourierMukai.DirectImageLocalization.quotientPushLocal`: the functor for `𝒪_{X,p}`.

## Main results

* `FourierMukai.DirectImageLocalization.isNoetherianSpace_strictHenselizationSpace`,
  `FourierMukai.DirectImageLocalization.isFlatHom_strictHenselizationSpaceHom`,
  `FourierMukai.DirectImageLocalization.isClosed_strictHenselizationClosedPoint`: the spectrum of
  `𝒪_{X,x}`.
* `IsStructureUnitIso.pullback_snd_strictHenselizationSpaceHom`,
  `IsStructureUnitIso.pullback_snd_stalkHom`: the condition on the unit passes to the projections.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 2.12 (3).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04KG and 08AH.

## Tags

étale local ring, strict henselization, derived direct image, Verdier quotient
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The closed point of a represented algebraic space whose scheme is the spectrum of a local ring
is a closed subset. -/
theorem isClosed_singleton_pointsEquivScheme_symm {T : BigFppfOver B S hS}
    {t : (BigFppfOver.toScheme B S hS).obj T} (ht : IsClosed {t}) :
    IsClosed ({(pointsEquivScheme B S hS T).symm t} : Set (Pts (Space.yonedaSpace B S hS T))) := by
  have h := ht.preimage (schemePointsHomeomorph B S hS T).continuous
  convert h using 1
  exact (Set.ext fun p ↦ (Equiv.eq_symm_apply (pointsEquivScheme B S hS T)))

section EtaleLocalRing

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace X)
  (hf : IsProperHom f) (x : GeometricPoint B S hS X.1)

include hX in
/-- The spectrum of the étale local ring `𝒪_{X,x}` of a Noetherian algebraic space is Noetherian
([Stacks, Tag 08AH]). -/
theorem isNoetherianSpace_strictHenselizationSpace :
    IsNoetherianSpace (strictHenselizationSpace X x) := by
  have : IsNoetherianRing (etaleLocalRing B S hS X.1 x) :=
    isNoetherianRing_etaleLocalRing_of_isLocallyNoetherian B S hS X.1 X.2 hX.2.2 x
  have : IsNoetherianRing (AlgebraicGeometry.etaleLocalRing (strictHenselizationSite X.2 x)
      (strictHenselizationChart X.2 x) (contains_strictHenselizationSite X.2 x)
      (strictHenselizationChartPoint X.2 x)) :=
    isNoetherianRing_of_ringEquiv _ (etaleLocalRingEquivChart X.2
      (strictHenselizationNbhd X.2 x) (strictHenselizationSite X.2 x)
      (contains_strictHenselizationSite X.2 x)).1
  have : AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (strictHenselizationObj X.2 x)) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec _))
  exact isNoetherian_yoneda_of_isNoetherian _

/-- The morphism `Spec 𝒪_{X,x} ⟶ X` is flat. -/
theorem isFlatHom_strictHenselizationSpaceHom : IsFlatHom (strictHenselizationSpaceHom X x) :=
  isFlat_strictHenselizationToSpace X.2 x

/-- The closed point of `Spec 𝒪_{X,x}` is a closed subset. -/
theorem isClosed_strictHenselizationClosedPoint :
    IsClosed ({strictHenselizationClosedPoint X.2 x} :
      Set (Pts (strictHenselizationSpace X x))) := by
  have h := isClosed_singleton_pointsEquivScheme_symm (T := strictHenselizationObj X.2 x)
    (IsLocalRing.isClosed_singleton_closedPoint (AlgebraicGeometry.etaleLocalRing
      (strictHenselizationSite X.2 x) (strictHenselizationChart X.2 x)
      (contains_strictHenselizationSite X.2 x) (strictHenselizationChartPoint X.2 x)))
  convert h
  exact (Equiv.eq_symm_apply (pointsEquivScheme B S hS _)).2
    (pointsToScheme_strictHenselizationClosedPoint X.2 x)

/-- **Definition 2.12** (`def:supported-functor`), (3): the functor `Φ^T` for the projection
`Y ×_X Spec 𝒪_{X,x} ⟶ Spec 𝒪_{X,x}` and the closed point, where `f : Y ⟶ X` is a proper morphism
of Noetherian algebraic spaces and `x` a geometric point of `X`.

Source statement: "Hence, the functor of [(2)] is defined for this
projection and the closed point of $\operatorname{Spec}(\mathcal{O}_{X,\overline{x}})$." -/
@[paper Lan26m "def:supported-functor-point"]
def quotientPushEtaleLocal :
    SupportedQuotient (pullback.snd f (strictHenselizationSpaceHom X x))
        {strictHenselizationClosedPoint X.2 x} ⥤
      (DbCohSupported (strictHenselizationSpace X x)
        {strictHenselizationClosedPoint X.2 x}).FullSubcategory :=
  quotientPush (pullback.snd f (strictHenselizationSpaceHom X x))
    (isNoetherianSpace_strictHenselizationSpace hX x)
    (isProperHom_snd_and_isNoetherianSpace hf
      (isNoetherianSpace_strictHenselizationSpace hX x)).1
    (isClosed_strictHenselizationClosedPoint x)

variable {f} in
include hf in
/-- If `f` is proper with `𝒪_X ≅ Rf_* 𝒪_Y`, then the projection to `Spec 𝒪_{X,x}` satisfies the
same condition.

Source statement: "Moreover, if $f$ satisfies the condition of [Definition 2.7], then so
does this projection." -/
@[paper Lan26m "def:supported-functor-point" "(unit)"]
theorem IsStructureUnitIso.pullback_snd_strictHenselizationSpaceHom (h : IsStructureUnitIso f) :
    IsStructureUnitIso (pullback.snd f (strictHenselizationSpaceHom X x)) :=
  h.pullback_snd hf (isFlatHom_strictHenselizationSpaceHom x)

end EtaleLocalRing

section LocalRing

variable {T : BigFppfOver B S hS} {Y : AlgebraicSpaces B S hS} (f : Y ⟶ Space.yonedaSpace B S hS T)
  (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T)) (hf : IsProperHom f)
  (p : (BigFppfOver.toScheme B S hS).obj T)

include hT in
/-- The spectrum of a local ring of a Noetherian scheme is Noetherian. -/
theorem isNoetherianSpace_stalkObject :
    IsNoetherianSpace (Space.yonedaSpace B S hS (stalkObject T p)) := by
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T) :=
    (exists_atlas_iff_forall_etale B S hS _ (fun U : Scheme.{u} ↦ IsLocallyNoetherian U)
      (Space.yonedaSpace B S hS T).2).1 hT.2.2 T (𝟙 _)
      ((isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_id B S hS _))
  have : AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (stalkObject T p)) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian
      (Spec (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p)))
  exact isNoetherian_yoneda_of_isNoetherian _

/-- The closed point of `Spec 𝒪_{T,p}` is a closed subset. -/
theorem isClosed_stalkClosedPoint :
    IsClosed ({stalkClosedPoint p} : Set (Pts (Space.yonedaSpace B S hS (stalkObject T p)))) :=
  isClosed_singleton_pointsEquivScheme_symm (T := stalkObject T p)
    (IsLocalRing.isClosed_singleton_closedPoint _)

/-- **Definition 2.12** (`def:supported-functor`), (3), for a scheme: the functor `Φ^T` for the
projection `Y ×_X Spec 𝒪_{X,p} ⟶ Spec 𝒪_{X,p}` and the closed point, where `f : Y ⟶ X` is a proper
morphism from an algebraic space to a Noetherian scheme and `p` a point of `X`.

Source statement: "If $X$ is a scheme, the same holds for the projection
$Y \times_X \operatorname{Spec}(\mathcal{O}_{X,x}) \to \operatorname{Spec}(\mathcal{O}_{X,x})$." -/
@[paper Lan26m "def:supported-functor-point" "(schemes)"]
def quotientPushLocal :
    SupportedQuotient (pullback.snd f (stalkHom T p)) {stalkClosedPoint p} ⥤
      (DbCohSupported (Space.yonedaSpace B S hS (stalkObject T p))
        {stalkClosedPoint p}).FullSubcategory :=
  quotientPush (pullback.snd f (stalkHom T p)) (isNoetherianSpace_stalkObject hT p)
    (isProperHom_snd_and_isNoetherianSpace hf (isNoetherianSpace_stalkObject hT p)).1
    (isClosed_stalkClosedPoint p)

variable {f} in
include hf in
/-- **Definition 2.12** (`def:supported-functor`), (3), the condition on the unit for a scheme `X`:
if `f` is proper with `𝒪_X ≅ Rf_* 𝒪_Y`, then the projection to `Spec 𝒪_{X,p}` satisfies the same
condition.

Source statement: "If $X$ is a scheme, the same holds for the projection
$Y \times_X \operatorname{Spec}(\mathcal{O}_{X,x}) \to \operatorname{Spec}(\mathcal{O}_{X,x})$." -/
@[paper Lan26m "def:supported-functor-point" "(unit, schemes)"]
theorem IsStructureUnitIso.pullback_snd_stalkHom (h : IsStructureUnitIso f) :
    IsStructureUnitIso (pullback.snd f (stalkHom T p)) :=
  h.pullback_snd hf (isFlat_stalkHom T p)

end LocalRing

end FourierMukai.DirectImageLocalization
