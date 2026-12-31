/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Defs
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.KernelIdealSheaf
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentAdicPullback
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSmulOfAffineCharts
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardBaseScalars
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleGradedAlgebraPullbackComp
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.ClosedSubspace
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Factorization

/-!
# The ideal of a closed subspace annihilated by an ideal of the base

Let `q : Y ⟶ Spec A` be a morphism of algebraic spaces and `J ⊆ A` an ideal.  For closed immersions
`j : Z' ⟶ Z` and `h : Z ⟶ Y` with ideals `I' ⊇ I` of `Z'` and `Z` in `𝒪_Y`, the direct image along
`h` of the ideal `𝓘` of `Z'` in `𝒪_Z` is `I' / I` (AxiomMath's `kernelIdealSheafPushforwardMap`).
If `J I' ⊆ I`, then `𝓘 · J 𝒪_Z = 0`.

## Main results

* `DCAG.DirectImageLocalization.idealSmul_kernelIdealSheaf_baseIdealSheaf_eq_bot`
* `DCAG.DirectImageLocalization.baseIdealSheaf_comp_schemeSpaceMap`: the ideal `J 𝒪_W`
  for a composite `W ⟶ Spec A' ⟶ Spec A` is `(J A') 𝒪_W`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of
  Theorem 7.4.

## Tags

closed subspace, sheaf of ideals, direct image
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open DCAG.Cohomology.SiteModules

namespace DCAG.DirectImageLocalization

universe u

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y Z Z' : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}

attribute [local instance] isMulCommutative_structureRingSheaf

/-- Let `φ : A ⟶ R` be a ring map to a commutative ring, and let `J ⊆ A` and `K ⊆ R` be ideals.
If `φ r s = 0` for all `r ∈ J` and `s ∈ K`, then `K · J R = 0`. -/
private theorem mul_map_eq_bot {A R : Type*} [Ring A] [Ring R] (hc : ∀ a b : R, a * b = b * a)
    {φ : A →+* R} {J : Ideal A} {K : Ideal R} (h : ∀ r ∈ J, ∀ s ∈ K, φ r * s = 0) :
    K * J.map φ = ⊥ := by
  refine le_bot_iff.1 (Ideal.mul_le.2 fun s hs b hb ↦ (hc s b).trans ?_)
  have hJ : J.map φ ≤ LinearMap.ker (LinearMap.toSpanSingleton R R s) :=
    Ideal.span_le.2 (by rintro _ ⟨r, hr, rfl⟩; exact h r hr s hs)
  exact hJ hb

/-- If `J I' ⊆ I` for the ideals `I` of `h : Z ⟶ Y` and `I'` of `j ≫ h`, then every `r ∈ J` maps
`I'` to zero in the direct image along `h` of the ideal of `j`: the kernel of `I' ⟶ h_*𝓘` is `I`. -/
private theorem globalSmul_comp_kernelIdealSheafPushforwardMap_eq_zero (q : Y ⟶ schemeSpace U)
    (h : Z ⟶ Y) (j : Z' ⟶ Z) {J : Ideal Γ((toScheme B S hS).obj U, ⊤)}
    (hJ : DCAG.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Y))
      (baseIdealSheaf q J) (kernelIdealSheaf B S hS (j ≫ h)) ≤ kernelIdealSheaf B S hS h)
    {r} (hr : r ∈ J) :
    globalSmul (structureRingSheaf B S hS Y) (globalFunctionsOfMap q r)
      (kernelIdealSheaf B S hS (j ≫ h)).toSheafOfModules ≫
        kernelIdealSheafPushforwardMap B S hS j h =
        (0 : (_ : Space.Modules.{u, u} B S hS Y.1 Y.2) ⟶ _) := by
  refine _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ ?_))
  refine (kernelIdealSheafPushforwardMap_app_eq_zero_iff B S hS j h V.unop _).2 ?_
  exact hJ V (DCAG.Sites.smul_mem_idealSmul (O := structureSheaf B S hS Y.1 Y.2) _
    (map_le_ringHomIdealSheaf_obj (hX := Y.2) (φ := globalFunctionsOfMap q) J V.unop
      (Ideal.mem_map_of_mem _ hr)) s.2)

/-- If `J I' ⊆ I` for the ideals `I` of the closed immersion `h : Z ⟶ Y` and `I'` of `j ≫ h`, then
the multiplication by every `r ∈ J` vanishes on the ideal of `j`. -/
private theorem globalSmul_kernelIdealSheaf_eq_zero (q : Y ⟶ schemeSpace U) (h : Z ⟶ Y)
    (hh : IsClosedImmersion B S hS h.hom) (j : Z' ⟶ Z) {J : Ideal Γ((toScheme B S hS).obj U, ⊤)}
    (hJ : DCAG.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Y))
      (baseIdealSheaf q J) (kernelIdealSheaf B S hS (j ≫ h)) ≤ kernelIdealSheaf B S hS h)
    {r} (hr : r ∈ J) :
    globalSmul (structureRingSheaf B S hS Z) (globalFunctionsOfMap (h ≫ q) r)
      (kernelIdealSheaf B S hS j).toSheafOfModules =
        (0 : (_ : Space.Modules.{u, u} B S hS Z.1 Z.2) ⟶ _) := by
  have := epi_kernelIdealSheafPushforwardMap B S hS j h hh
  refine (fullyFaithfulModulePushforward B S hS h hh).map_injective ?_
  refine (modulePushforward_map_globalSmul_pullbackToGlobalFunctions B S hS h q _ r).trans ?_
  refine Eq.trans ?_ (Functor.map_zero _ _ _).symm
  refine (cancel_epi (kernelIdealSheafPushforwardMap B S hS j h)).1 ?_
  refine (comp_globalSmul (structureRingSheaf B S hS Y) _
    (kernelIdealSheafPushforwardMap B S hS j h)).trans (Eq.trans ?_ comp_zero.symm)
  exact globalSmul_comp_kernelIdealSheafPushforwardMap_eq_zero q h j hJ hr

/-- Let `j : Z' ⟶ Z` be a morphism and `h : Z ⟶ Y` a closed immersion of algebraic spaces, let `I'`
and `I` be the ideals of `j ≫ h` and `h` in `𝒪_Y`, and let `J` be an ideal of `A`, for a morphism
`q : Y ⟶ Spec A`.  If `J I' ⊆ I`, then `𝓘 · J 𝒪_Z = 0` for the ideal `𝓘` of `j` in `𝒪_Z`. -/
theorem idealSmul_kernelIdealSheaf_baseIdealSheaf_eq_bot (q : Y ⟶ schemeSpace U) (h : Z ⟶ Y)
    (hh : IsClosedImmersion B S hS h.hom) (j : Z' ⟶ Z) (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (hJ : DCAG.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Y))
      (baseIdealSheaf q J) (kernelIdealSheaf B S hS (j ≫ h)) ≤ kernelIdealSheaf B S hS h) :
    DCAG.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j) (baseIdealSheaf (h ≫ q) J) = ⊥ := by
  refine (eq_idealSmul_of_forall_isAffine _ _ _ fun V hV ↦ ?_).symm
  refine Eq.trans ?_ ((congrArg _ (ringHomIdealSheaf_obj_of_isAffine (hX := Z.2)
    (φ := globalFunctionsOfMap (h ≫ q)) J V hV).symm))
  refine (SheafOfModules.Submodule.bot_obj _ (op V)).trans (mul_map_eq_bot
    (structureRingSheaf_mul_comm B S hS Z (op V)) fun r hr s hs ↦ ?_).symm
  exact congrArg Subtype.val (congrArg (fun g ↦ g.val.app (op V)
    ⟨s, hs⟩)
      (globalSmul_kernelIdealSheaf_eq_zero q h hh j hJ hr))

/-- For ring maps `φ : A ⟶ A'` and `θ : A' ⟶ Γ(Y, 𝒪_Y)` and an ideal `J` of `A`, the ideal of `𝒪_Y`
generated by `J` is generated by `J A'`. -/
private theorem ringHomIdealSheaf_comp {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (θ : A' →+* GlobalFunctionRing (structureSheaf B S hS Y.1 Y.2)) (J : Ideal A) :
    ringHomIdealSheaf Y.1 Y.2 (θ.comp φ) J = ringHomIdealSheaf Y.1 Y.2 θ (J.map φ) :=
  structureSubmodule_ext_of_forall_isAffine B S hS Y _ _ fun A hA ↦
    (ringHomIdealSheaf_obj_of_isAffine J A hA).trans ((Ideal.map_map φ
      (ringHomChartHom Y.1 Y.2 θ A)).symm.trans (ringHomIdealSheaf_obj_of_isAffine _ A hA).symm)

/-- For a composite `W ⟶ Spec A' ⟶ Spec A` and an ideal `J` of `A`, the ideal `J 𝒪_W` is
`(J A') 𝒪_W`. -/
theorem baseIdealSheaf_comp_schemeSpaceMap {U' : BigFppfOver B S hS} (p : Y ⟶ schemeSpace U')
    (c : U' ⟶ U) (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    baseIdealSheaf (p ≫ schemeSpaceMap c) J =
      baseIdealSheaf p (J.map ((toScheme B S hS).map c).appTop.hom) := by
  have hc : globalFunctionsOfMap (p ≫ schemeSpaceMap c) =
      (globalFunctionsOfMap p).comp ((toScheme B S hS).map c).appTop.hom :=
    RingHom.ext fun a ↦ pullbackToGlobalFunctions_comp_schemeSpaceMap B S hS _ p c a
  exact (congrArg (ringHomIdealSheaf Y.1 Y.2 · J) hc).trans (ringHomIdealSheaf_comp _ _ J)

end DCAG.DirectImageLocalization
