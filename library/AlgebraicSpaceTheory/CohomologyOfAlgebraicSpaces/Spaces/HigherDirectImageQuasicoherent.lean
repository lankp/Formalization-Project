/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineTargetHigherDirectImageQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingSpacesGraph
public import Preliminaries.DerivedCategories.WeakSerreRightDerivedOfAcyclicComplex
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Higher direct images of quasi-coherent modules are quasi-coherent

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces over `S` and `F`
a quasi-coherent `𝒪_X`-module.  Then `R^n f_*F` is quasi-coherent for every `n`.

The question is local on `Y`, so `Y` may be affine.  Let `g : U ⟶ X` be a surjective étale morphism
from an affine scheme.  Then `F` embeds in `g_*g^*F` with quasi-coherent cokernel, `g ≫ f` is
affine, and `R^n f_*F` is quasi-coherent by induction on `n`, once the `R^q g_*` are known.  If `f`
is separated, `g` is affine; in general `g` is separated.

## Main results

* `isQuasicoherentOnSite_rightDerived_of_surjective_etale_chart`: the induction on `n`.
* `isQuasicoherentOnSite_rightDerived_modulePushforward_of_isAffineSpace_target`: the case of an
  affine `Y`.
* `isQuasicoherentOnSite_rightDerived_modulePushforward'`: the general case.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03F3, 03FZ, 03H6, 03KS, 03M1, 0720, 0734,
  073H, 07U8, 08GB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Affine morphisms -/

/-- The higher direct images of a quasi-coherent module along an affine morphism are quasi-coherent.
-/
theorem isQuasicoherentOnSite_rightDerived_modulePushforward_of_isAffineHom
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (haff : IsAffineHom B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (n : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (((modulePushforward B S hS f).rightDerived n).obj F).IsQuasicoherentOnSite := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  obtain _ | n := n
  · exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((modulePushforward B S hS f).rightDerivedZeroIsoSelf.app F).symm
      (isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS f haff F hF)
  · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero
      (isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite
        B S hS f haff F hF
        (n + 1) n.succ_pos)

/-! ### The embedding into the direct image of an étale chart -/

variable {X Y : AlgebraicSpaces B S hS}

/-- The unit `M ⟶ g_*g^*M` for a surjective étale chart `g` is a monomorphism. -/
theorem mono_etaleModulePullbackAdjunction_unit_app (U : BigFppfOver B S hS)
    (g : schemeSpace U ⟶ X) (hg : IsEtale B S hS g.hom)
    (hgs : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    Mono ((etaleModulePullbackAdjunction B S hS g hg).unit.app M) :=
  have := faithful_etaleModulePullback.{u, u} B S hS U g hg hgs
  (etaleModulePullbackAdjunction B S hS g hg).unit_mono_of_L_faithful M

/-! ### The induction on the degree -/

/-- Let `g : U ⟶ X` be a surjective étale chart whose higher direct images preserve quasi-coherence,
such that `g ≫ f` has quasi-coherent direct images and no higher ones.  Then the higher direct
images along `f` preserve quasi-coherence. -/
theorem isQuasicoherentOnSite_rightDerived_of_surjective_etale_chart (f : X ⟶ Y)
    (U : BigFppfOver B S hS) (g : schemeSpace U ⟶ X) (hg : IsEtale B S hS g.hom)
    (hgs : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g.hom)
    (hgq : ∀ H : Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2,
      H.IsQuasicoherentOnSite → ∀ q,
        have := hasInjectiveResolutions_modules B S hS (schemeSpace U).1 (schemeSpace U).2
        (((modulePushforward B S hS g).rightDerived q).obj H).IsQuasicoherentOnSite)
    (hfgq : ∀ H : Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2,
      H.IsQuasicoherentOnSite →
        ((modulePushforward B S hS (g ≫ f)).obj H).IsQuasicoherentOnSite)
    (hfg : ∀ H : Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2,
      H.IsQuasicoherentOnSite → ∀ q, 0 < q →
        have := hasInjectiveResolutions_modules B S hS (schemeSpace U).1 (schemeSpace U).2
        IsZero (((modulePushforward B S hS (g ≫ f)).rightDerived q).obj H))
    (n : ℕ) (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (((modulePushforward B S hS f).rightDerived n).obj F).IsQuasicoherentOnSite := by
  have := hasInjectiveResolutions_modules B S hS (schemeSpace U).1 (schemeSpace U).2
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
  have := quasicoherentSheaves_isWeakSerreClass_schemeUniverse B S hS X.1 X.2
  have := quasicoherentSheaves_isWeakSerreClass_schemeUniverse B S hS Y.1 Y.2
  have := preservesFiniteLimits_etaleModulePullback B S hS g hg
  have : (modulePushforward B S hS g).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (etaleModulePullbackAdjunction B S hS g hg)
  let e := modulePushforwardCompIso B S hS g f
  exact DCAG.Cohomology.RightDerivedCoEdge.prop_rightDerived_of_exists_mono_map
    (modulePushforward B S hS f) (modulePushforward B S hS g)
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u} (ringSheaf
      (smallEtaleRingedSite B S hS (schemeSpace U).1 (schemeSpace U).2).O))
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u} (ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O))
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u} (ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O))
    hgq (fun H hH ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso (e.app H).symm (hfgq H hH))
    (fun H hH q hq ↦ IsZero.of_iso (hfg H hH q hq)
      ((ModuleSheafCohomology.rightDerivedIso e q).app H))
    (fun M hM ↦ ⟨_, (etaleModulePullbackAdjunction B S hS g hg).unit.app M,
      mono_etaleModulePullbackAdjunction_unit_app B S hS U g hg hgs M,
      isQuasicoherentOnSite_etaleModulePullback B S hS g hg M hM,
      ObjectProperty.prop_cokernel _ _ hM
        (SheafOfModules.IsQuasicoherentOnSite.of_iso
          ((modulePushforward B S hS g).rightDerivedZeroIsoSelf.app _)
          (hgq _ (isQuasicoherentOnSite_etaleModulePullback B S hS g hg M hM) 0))⟩)
    n F hF

/-! ### Separated morphisms to an affine target -/

/-- Let `f : X ⟶ Y` be separated with `X` quasi-compact and `Y` affine.  Then `R^n f_*F` is
quasi-coherent for every quasi-coherent `F`. -/
theorem isQuasicoherentOnSite_rightDerived_modulePushforward_of_isSeparated_of_isAffineSpace
    (f : X ⟶ Y) (hY : IsAffineSpace B S hS Y.1) (hX : IsQuasiCompactSpace B S hS X.1)
    (hf : IsSeparated B S hS f.hom) (n : ℕ) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (((modulePushforward B S hS f).rightDerived n).obj F).IsQuasicoherentOnSite := by
  obtain ⟨U, g, hU, hgs, hg⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  let g' : schemeSpace U ⟶ X := ObjectProperty.homMk g
  have hfg : IsAffineHom B S hS (g' ≫ f).hom :=
    isAffineHom_of_isAffineSpace B S hS _ (isAffineSpace_yoneda B S hS U hU) hY
  have hga : IsAffineHom B S hS g'.hom :=
    isAffineHom_of_isAffineHom_comp_of_isSeparated B S hS g f.hom hfg hf
  exact isQuasicoherentOnSite_rightDerived_of_surjective_etale_chart B S hS f U g' hg hgs
    (fun H hH q ↦ isQuasicoherentOnSite_rightDerived_modulePushforward_of_isAffineHom B S hS g'
      hga H hH q)
    (fun H hH ↦ isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS (g' ≫ f) hfg H hH)
    (fun H hH q hq ↦ isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite
      B S hS (g' ≫ f) hfg H hH q hq) n F hF

/-! ### An affine target -/

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated with `Y` affine.  Then `X` has a surjective
étale chart `g : U ⟶ X` such that `g` is separated and quasi-compact and `g ≫ f` is affine. -/
theorem exists_surjective_etale_chart_of_isAffineSpace (f : X ⟶ Y)
    (hY : IsAffineSpace B S hS Y.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) :
    ∃ (U : BigFppfOver B S hS) (g : schemeSpace U ⟶ X),
      IsEtale B S hS g.hom ∧
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
        (BigFppfOver.toScheme B S hS)).presheaf g.hom ∧
      IsSeparated B S hS g.hom ∧ IsQuasiCompact B S hS g.hom ∧
      IsAffineHom B S hS (g ≫ f).hom := by
  obtain ⟨U, g, hU, hgs, hg⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1
      (isQuasiCompactSpace_source_of_isQuasiCompact B S hS Y.2 hY.isQuasiCompactSpace hfqc)
  let g' : schemeSpace U ⟶ X := ObjectProperty.homMk g
  have hfg : IsAffineHom B S hS (g' ≫ f).hom :=
    isAffineHom_of_isAffineSpace B S hS _ (isAffineSpace_yoneda B S hS U hU) hY
  exact ⟨U, g', hg, hgs, isSeparated_of_isEtale_of_isAffine B S hS X.2 U hU g hg,
    isQuasiCompact_of_comp_of_isQuasiSeparated B S hS g f.hom (isAlgebraicSpace_yoneda B S hS U)
      Y.2 (isQuasiCompact_of_isAffineHom B S hS _ (isAlgebraicSpace_yoneda B S hS U) Y.2 hfg)
      hfqs, hfg⟩

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated with `Y` affine.  Then `R^n f_*F` is
quasi-coherent for every quasi-coherent `F`. -/
theorem isQuasicoherentOnSite_rightDerived_modulePushforward_of_isAffineSpace_target (f : X ⟶ Y)
    (hY : IsAffineSpace B S hS Y.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (n : ℕ) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (((modulePushforward B S hS f).rightDerived n).obj F).IsQuasicoherentOnSite := by
  obtain ⟨U, g, hg, hgs, hgsep, hgqc, hfg⟩ :=
    exists_surjective_etale_chart_of_isAffineSpace B S hS f hY hfqc hfqs
  refine isQuasicoherentOnSite_rightDerived_of_surjective_etale_chart B S hS f U g hg hgs
    (fun H hH q ↦ ?_)
    (fun H hH ↦ isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS (g ≫ f) hfg H hH)
    (fun H hH q hq ↦ isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite
      B S hS (g ≫ f) hfg H hH q hq) n F hF
  have := hH
  exact isQuasicoherentOnSite_rightDerived_of_forall_affine_chart B S hS g hgqc
    (isQuasiSeparated_of_isSeparated B S hS hgsep) H q
    fun V hV _ _ hqcs ↦
      isQuasicoherentOnSite_rightDerived_modulePushforward_of_isSeparated_of_isAffineSpace B S hS
        _ (isAffineSpace_yoneda B S hS _ hV) hqcs
        (isSeparated_of_isPullback B S hS (isPullback_chartBaseChangeProjection B S hS g V).flip
          hgsep) q _
        (isQuasicoherentOnSite_etaleModulePullback B S hS (chartBaseChangeInclusion B S hS g V)
          (isEtale_chartBaseChangeInclusion B S hS g V) H hH)

/-! ### The general case -/

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces over `S` and
`F` a quasi-coherent `𝒪_X`-module.  Then `R^i f_*F` is quasi-coherent for every `i`. -/
@[stacks 0720]
theorem isQuasicoherentOnSite_rightDerived_modulePushforward'
    (f : X ⟶ Y) (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite] (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (((modulePushforward B S hS f).rightDerived i).obj F).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_rightDerived_of_forall_affine_chart B S hS f hfqc hfqs F i
    fun V hV hqc hqs _ ↦
      isQuasicoherentOnSite_rightDerived_modulePushforward_of_isAffineSpace_target B S hS
        (chartBaseChangeProjection B S hS f V)
        (isAffineSpace_yoneda B S hS ((SmallEtale.toOver B S hS Y.1).obj V) hV) hqc hqs i _
        (isQuasicoherentOnSite_etaleModulePullback B S hS
          (chartBaseChangeInclusion B S hS f V)
          (isEtale_chartBaseChangeInclusion B S hS f V) F inferInstance)

end AlgebraicGeometry.Space

end
