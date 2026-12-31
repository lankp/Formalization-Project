/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Divisors.ReflexiveStalk.Basic
import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.MoreOnAlgebra.BaseChange
import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.FaithfullyFlatDescent
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
import Preliminaries.DerivedCategories.DerivedCategory.QuasiIsoFromDerivedIso
import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexModelTransport
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexSyntomicDescent
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.ProperOverLocalBase
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Pullback
import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic

/-!
# The restriction of a dualizing complex to the spectrum of a local ring

Let $\omega$ be a dualizing complex on a Noetherian scheme `W`, `w` a point of `W` and
$p \colon \operatorname{Spec}(\mathcal{O}_{W,w}) \to W$ the canonical morphism.  Then
$\mathbf{L}p^*\omega$ is a dualizing complex.

## Main results

* `DCAG.Duality.isDualizingComplex_pullbackQCoh_fromSpecStalk`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A7G and 0A87.

## Tags

dualizing complex, local ring, localization
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace DCAG.Duality

/-- The functions on an affine open neighbourhood `V` of `w` have the functions on
$\operatorname{Spec}(\mathcal{O}_{W,w})$ as a localization. -/
private theorem exists_isLocalization_appLE_fromSpecStalk {W : Scheme.{u}} (w : W) {V : W.Opens}
    (hV : IsAffineOpen V) (hw : w ∈ V) (h : ⊤ ≤ W.fromSpecStalk w ⁻¹ᵁ V) :
    ∃ S : Submonoid Γ(W, V), @IsLocalization _ _ S Γ(Spec (W.presheaf.stalk w), ⊤) _
      ((W.fromSpecStalk w).appLE V ⊤ h).hom.toAlgebra := by
  let : Algebra Γ(W, V) (W.presheaf.stalk w) := (W.presheaf.germ V w hw).hom.toAlgebra
  let : Algebra Γ(W, V) Γ(Spec (W.presheaf.stalk w), ⊤) :=
    ((W.fromSpecStalk w).appLE V ⊤ h).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨w, hw⟩
  refine ⟨(hV.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl, ?_⟩
  refine IsLocalization.isLocalization_of_algEquiv _
    (AlgEquiv.ofRingEquiv
      (f := (Scheme.ΓSpecIso (W.presheaf.stalk w)).symm.commRingCatIsoToRingEquiv) fun a ↦ ?_)
  have key : (W.fromSpecStalk w).appLE V ⊤ h =
      W.presheaf.germ V w hw ≫ (Scheme.ΓSpecIso (W.presheaf.stalk w)).inv := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hw, Category.assoc, Category.assoc,
      ← Functor.map_comp]
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((Spec (W.presheaf.stalk w)).presheaf.map_id _)).trans
      (Category.comp_id _))
  exact (congrArg (fun f ↦ f.hom a) key).symm

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- The statement in the standard model of the derived category. -/
private theorem isDualizingComplex_derivedPullback_fromSpecStalk {W : Scheme.{u}}
    [IsLocallyNoetherian W] (w : W) {K : DerivedCategory W.Modules} (hK : IsDualizingComplex K) :
    IsDualizingComplex ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      (W.fromSpecStalk w).toLRSHom.toShHom).obj K) := by
  obtain ⟨V, hV, hw, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
  have h : ⊤ ≤ W.fromSpecStalk w ⁻¹ᵁ V := fun x _ ↦ by
    have hx : W.fromSpecStalk w x ∈ Set.range (W.fromSpecStalk w) := ⟨x, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hx
    exact hx.mem_open V.isOpen hw
  have : IsNoetherianRing Γ(W, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  obtain ⟨M, hM, ⟨e⟩⟩ := hK V hV
  obtain ⟨S, hS⟩ := exists_isLocalization_appLE_fromSpecStalk w hV hw h
  algebraize [((W.fromSpecStalk w).appLE V ⊤ h).hom]
  exact isDualizingComplex_of_isTildeModelOn_top
    (Dualizing.isDualizingComplex_totalDerivedExtensionScalars_isLocalization S M hM)
    ⟨Scheme.Modules.restrictedDerivedPullbackModelIso _ hV (isAffineOpen_top _) h K M e⟩

end Standard

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- The restriction of a dualizing complex $\omega$ on `W` to
$\operatorname{Spec}(\mathcal{O}_{W,w})$ is a dualizing complex. -/
theorem isDualizingComplex_pullbackQCoh_fromSpecStalk {W : Scheme.{u}} [IsNoetherian W] (w : W)
    {ω : quasiCoherentDerivedCategory W} (hω : IsDualizingComplex ω.obj) :
    IsDualizingComplex ((pullbackQCoh (W.fromSpecStalk w)).obj ω).obj := by
  let p := W.fromSpecStalk w
  let E := Scheme.Modules.derivedModelEquiv W
  let K := E.inverse.obj ω.obj
  let i : E.functor.obj K ≅ ω.obj := E.counitIso.app ω.obj
  have hK := IsDualizingComplex.standard_of_locallySmall (isDualizingComplex_of_iso i.symm hω)
  exact isDualizingComplex_of_iso
    ((DCAG.DerivedModel.schemeDerivedPullbackStandardModelEquivIso p).app K ≪≫
      (derivedPullback p).mapIso i)
    (isDualizingComplex_derivedPullback_fromSpecStalk w hK).locallySmall_of_standard

end DCAG.Duality
