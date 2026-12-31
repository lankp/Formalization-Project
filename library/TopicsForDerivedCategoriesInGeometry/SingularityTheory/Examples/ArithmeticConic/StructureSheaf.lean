/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpaceYoneda
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureUnitAffine
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.Family

/-!
# The derived direct image of the structure sheaf of the conic `xy = 25z²` over `ℤ[√-3]`

Let `R = ℤ[√-3]` and let `f : Y ⟶ Spec R` be the conic `xy = 25z²`.  Then `𝒪 ⟶ Rf_*𝒪_Y` is an
isomorphism, and so is `𝒪_T ⟶ R(f_T)_*𝒪` for the base change `f_T` of `f` to an integral Noetherian
affine scheme `T` over `Spec R`, in particular for the spectrum `T` of a field.

## Main results

* `DCAG.Examples.ArithmeticConic.isIso_structureUnit_conic`: the unit for `f`.
* `DCAG.Examples.ArithmeticConic.isIso_structureUnit_of_isPullback_conic`: the unit for the
  base changes of `f` to integral Noetherian affine schemes.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory DCAG.Models.GenusZero
open DCAG.Examples.Elliptic DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

namespace DCAG.Examples.ArithmeticConic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u})

/-- `Spec ℤ[√-3]` lies in every big fppf site. -/
local notation "hR" => Space.contains_spec_of_countable B BaseRing

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the derived direct image of `𝒪_Y`:
`𝒪_{Spec R} ⟶ Rf_*𝒪_Y` is an isomorphism.

Source statement: "Since $S$ is affine, [Tags 01XJ & 01XK] imply the canonical morphism
$\mathcal{O}_S\to\mathbf{R}f_\ast\mathcal{O}_Y$ is an isomorphism." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(direct image)"]
theorem isIso_structureUnit_conic : IsIso (structureUnit (conic hR)) := by
  have h := isIso_constants_and_isZero_cohomology_conic.{u}
  have := h.1
  exact DCAG.Examples.isIso_structureUnit_schemeSpaceMap (conicSiteHom hR)
    (inferInstanceAs (IsAffine (Spec (.of BaseRing.{u}))))
    (isQuasiCompact_of_isProper (isProperHom_conic B))
    (isQuasiSeparated_of_isProper (isProperHom_conic B))
    (IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of BaseRing.{u})).inv conicMap.appTop) h.2

/-- The base change of the conic to an affine scheme `T` over `Spec R` is a conic `xy = az²` over
`Γ(T, 𝒪)`, with structure morphism `conicToSpec a` followed by `Spec Γ(T, 𝒪) ≅ T`. -/
private theorem exists_isPullback_conicToSpec_isoSpec_inv {T : Scheme.{u}} [IsAffine T]
    (t : T ⟶ Spec (.of BaseRing.{u})) :
    ∃ (a : Γ(T, ⊤)) (g : conicScheme a ⟶ conicOverBase),
      IsPullback g (conicToSpec a ≫ T.isoSpec.inv) conicMap t := by
  let φ : CommRingCat.of BaseRing.{u} ⟶ Γ(T, ⊤) := Spec.preimage (T.isoSpec.inv ≫ t)
  have hφ : Spec.map φ = T.isoSpec.inv ≫ t := Spec.map_preimage _
  obtain ⟨g, hg⟩ := exists_isPullback_conicMap φ.hom rfl
  refine ⟨φ.hom 25, g, hg.of_iso (Iso.refl _) (Iso.refl _) T.isoSpec.symm (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp
  · simp
  · simp
  · simpa using hφ

/-- For an integral Noetherian affine scheme `T` and `a ∈ Γ(T, 𝒪)`, the structure morphism of the
conic `xy = az²` over `T` induces an isomorphism on global functions. -/
private theorem isIso_appTop_conicToSpec_isoSpec_inv {T : Scheme.{u}} [IsAffine T] [IsIntegral T]
    [IsLocallyNoetherian T] (a : Γ(T, ⊤)) :
    IsIso (conicToSpec a ≫ T.isoSpec.inv).appTop := by
  have : IsNoetherianRing Γ(T, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top T⟩
  have h1 := isIso_constants_conicToSpec a
  have h2 : IsIso (conicToSpec a).appTop :=
    IsIso.of_isIso_comp_left (Scheme.ΓSpecIso Γ(T, ⊤)).inv _
  rw [Scheme.Hom.comp_appTop]
  have h3 : IsIso T.isoSpec.inv.appTop := inferInstanceAs (IsIso (Scheme.Γ.map T.isoSpec.inv.op))
  exact IsIso.comp_isIso' h3 h2

/-- The base change of the conic to an integral Noetherian affine scheme `T` over `Spec R`: there
are a scheme `W` and a proper morphism `W ⟶ T` in the site, cartesian over the conic, such that
`Γ(T, 𝒪) ⟶ Γ(W, 𝒪)` is an isomorphism and `H^q(W, 𝒪_W) = 0` for `q > 0`. -/
theorem exists_isPullback_conicSiteHom (T : BigFppfOver B _ hR)
    [IsAffine ((BigFppfOver.toScheme B _ hR).obj T)]
    [IsIntegral ((BigFppfOver.toScheme B _ hR).obj T)]
    [IsLocallyNoetherian ((BigFppfOver.toScheme B _ hR).obj T)] (t : T ⟶ baseObject hR) :
    ∃ (W : BigFppfOver B _ hR) (g : W ⟶ conicObject hR) (π : W ⟶ T),
      IsPullback g π (conicSiteHom hR) t ∧
      IsProper ((BigFppfOver.toScheme B _ hR).map π) ∧
      IsIso ((BigFppfOver.toScheme B _ hR).map π).appTop ∧
      ∀ q, 0 < q → Limits.IsZero (((DCAG.Cohomology.sectionsFunctor
        ((BigFppfOver.toScheme B _ hR).obj W) ⊤).rightDerived q).obj
          (SheafOfModules.unit ((BigFppfOver.toScheme B _ hR).obj W).ringCatSheaf)) := by
  let T' : Scheme.{u} := (BigFppfOver.toScheme B _ hR).obj T
  let t' : T' ⟶ Spec (.of BaseRing.{u}) := (BigFppfOver.toScheme B _ hR).map t
  have : IsNoetherianRing Γ(T', ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top T'⟩
  obtain ⟨a, g, hp⟩ := exists_isPullback_conicToSpec_isoSpec_inv t'
  let p : conicScheme a ⟶ T' := conicToSpec a ≫ T'.isoSpec.inv
  have hW : B.Contains (conicScheme a) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact p T.left.property
  have hT : t.left.hom ≫ 𝟙 (Spec (.of BaseRing.{u})) = T.hom.hom :=
    congrArg (fun a ↦ a.hom) (Over.w t)
  let W : BigFppfOver B _ hR := Over.mk (⟨p⟩ ≫ T.hom : B.obj hW ⟶ B.obj hR)
  let π : W ⟶ T := Over.homMk ⟨p⟩ rfl
  let γ : W ⟶ conicObject hR := Over.homMk ⟨g⟩ (ObjectProperty.hom_ext _ (by
    change g ≫ conicMap = p ≫ T.hom.hom
    exact hp.w.trans (congrArg (p ≫ ·) ((Category.comp_id _).symm.trans hT))))
  refine ⟨W, γ, π, IsPullback.of_map (BigFppfOver.toScheme B _ hR) ?_ hp, ?_, ?_, fun q hq ↦
    isZero_rightDerived_sections_conicScheme _ hq⟩
  · exact Over.OverMorphism.ext (ObjectProperty.hom_ext _ hp.w)
  · exact inferInstanceAs (IsProper p)
  · exact isIso_appTop_conicToSpec_isoSpec_inv a

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the base changes. The derived direct image of
the structure sheaf of a base change of the conic: let `T` be an integral Noetherian affine scheme
over `Spec R`, for example the spectrum of a field, and `f' : W ⟶ T` the base change of
`f : Y ⟶ Spec R`. Then `𝒪_T ⟶ Rf'_*𝒪_W` is an isomorphism.

Source statement: "The same argument shows that $L\to\mathbf{R}\Gamma(Y_L,\mathcal{O}_{Y_L})$ is an
isomorphism for every morphism $\operatorname{Spec}(L)\to S$ from a field (where $Y_L$ is the base
change of $Y$)." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(direct image over a field)"]
theorem isIso_structureUnit_of_isPullback_conic {T : BigFppfOver B _ hR}
    [IsAffine ((BigFppfOver.toScheme B _ hR).obj T)]
    [IsIntegral ((BigFppfOver.toScheme B _ hR).obj T)]
    [IsLocallyNoetherian ((BigFppfOver.toScheme B _ hR).obj T)] {W : AlgebraicSpaces B _ hR}
    {g : W ⟶ total hR} {f' : W ⟶ schemeSpace T} {t : schemeSpace T ⟶ base hR}
    (sq : IsPullback g f' (conic hR) t) : IsIso (structureUnit f') := by
  obtain ⟨t, rfl⟩ := (schemeSpaceFunctor B _ hR).map_surjective t
  obtain ⟨W', γ, π, hπ, hprop, h0, hq⟩ := exists_isPullback_conicSiteHom B T t
  have hπ' : IsPullback (schemeSpaceMap γ) (schemeSpaceMap π) (conic hR) (schemeSpaceMap t) :=
    IsPullback.of_map (ObjectProperty.ι _)
      (((schemeSpaceFunctor B _ hR).map_comp _ _).symm.trans
        ((congrArg _ hπ.w).trans ((schemeSpaceFunctor B _ hR).map_comp _ _)))
      (hπ.map yoneda)
  have hprop' : AlgebraicSpace.IsProperHom (schemeSpaceMap π) :=
    (Examples.Elliptic.isProper_yoneda_map_iff π).2 hprop
  have h := DCAG.Examples.isIso_structureUnit_schemeSpaceMap π ‹_›
    (isQuasiCompact_of_isProper hprop') (isQuasiSeparated_of_isProper hprop') h0 hq
  have hsq : IsPullback (sq.isoIsPullback _ _ hπ').hom f' (schemeSpaceMap π) (𝟙 _) :=
    .of_horiz_isIso ⟨by simp⟩
  exact DCAG.Examples.isIso_structureUnit_of_isPullback hsq
    (isQuasiCompact_of_isProper hprop') (isQuasiSeparated_of_isProper hprop')
    (AlgebraicSpace.isFlatHom_id _) h

end DCAG.Examples.ArithmeticConic
