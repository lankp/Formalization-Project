/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.TorConverse
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.TorIndependentOfFlat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedModulePushforwardLeftTExact
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineTorAmplitude
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.MorphismOfAdjoints
public import TopicsForDerivedCategoriesInGeometry.Perfectness.FibreBounds
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Basic

/-!
# GL26 Lemma 7.20, (1) ⟹ (3), the affine case

Guisado Villalgordo–Lank (GL26), **Lemma 7.20** (`lem:characterize_tor-independence`),
(1) ⟹ (3), affine case (Lipman, Lemma 3.10.3.1): `torIndependent_of_thetaIsoAtStructure`. For affine
`U₀ ⟶ W₀ ⟵ V₀` with rings `A ⟵ R ⟶ C` and a fibered square `X' ⟶ U, X' ⟶ V` over `W` of represented
spaces, if `θ` is invertible at `𝒪_U` then `Tor_i^R(A, C) = 0` for `i > 0`.

## Main definitions

* `pushedRing`: `Γ(U₀, 𝒪)` as a `Γ(W₀, 𝒪)`-module, placed in degree `0`.
* `pushStructureIso`: `R(uw)_*𝒪_U ≅ Φ_R(A[0])`.

## Main results

* `torIndependent_of_isZero_homology`: Tor independence from the cohomology of a derived base
  change..
* `torIndependent_congr`: `Algebra.TorIndependent` along equal structure maps.
* `appLE_top_top`: The ring map `Γ(W₀) ⟶ Γ(U₀)` of the statement (`appLE ⊤ ⊤`) is `appTop`.
* `theta_source_eq`: The source of `θ` at `𝒪_U`, as an object of `D(𝒪_V)`.
* `theta_target_eq`: The target of `θ` at `𝒪_U`, as an object of `D(𝒪_V)`.
* `isZero_homology_of_iso`: The geometric step of the affine case (Lipman, Lemma 3.10.3.1).
* `torIndependent_of_thetaIsoAtStructure`: The affine case of Lemma 7.20, (1) ⟹ (3)
  (`lem:characterize_tor-independence`; Lipman, Lemma 3.10.3.1).

## Implementation notes

The algebras of the statement are given by `appLE ⊤ ⊤`, which is `appTop` (`appLE_top_top`).

The proof uses AxiomMath's `isZero_representedAffineAssociated_obj_iff`.

## References

* [GL26] Lemma 7.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 00M3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

section Algebra

open CochainComplex.DerivedExtensionScalars

/-- **Tor independence from the cohomology of a derived base change.**  For ring maps
`a : R → A`, `c : R → C`, if `Hⁱ(A[0] ⊗ᴸ_R C) = 0` for `i < 0`, then `Tor_i^R(A, C) = 0` for
`i > 0` (AxiomMath's `RingTheory.TorIndependence.derivedExtensionSingleIsoTor`:
`H^{-i}(A[0] ⊗ᴸ_R C) ≅ Tor_i^R(C, A)`, and the symmetry of Tor, Stacks 00M3). -/
theorem torIndependent_of_isZero_homology {R A C : Type u} [CommRing R] [CommRing A]
    [CommRing C] (a : R →+* A) (c : R →+* C)
    (h : ∀ i : ℕ, 0 < i → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (-(i : ℤ))).obj
      ((totalDerivedExtensionScalars.{u, u, u} c).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          ((ModuleCat.restrictScalars.{u, u, u} a).obj (ModuleCat.of A A)))))) :
    letI := a.toAlgebra
    letI := c.toAlgebra
    Algebra.TorIndependent R A C := by
  let _ := a.toAlgebra
  let _ := c.toAlgebra
  refine Algebra.TorIndependent.symm fun p hp ↦ ?_
  have e := (RingTheory.TorIndependence.derivedExtensionSingleIsoTor (R := R) (R' := C) p).app
    (ModuleCat.of R A)
  exact ((ModuleCat.restrictScalars.{u, u, u} (algebraMap R C)).map_isZero (h p hp)).of_iso e.symm

/-- `Algebra.TorIndependent` along equal structure maps. -/
theorem torIndependent_congr {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
    {a a' : R →+* A} {c c' : R →+* C} (ha : a = a') (hc : c = c')
    (h : letI := a.toAlgebra
      letI := c.toAlgebra
      Algebra.TorIndependent R A C) :
    letI := a'.toAlgebra
    letI := c'.toAlgebra
    Algebra.TorIndependent R A C := by
  subst ha hc
  exact h

end Algebra

/-! ### The affine pushforward of the structure sheaf -/

section Push

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U₀ W₀ : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)] [IsAffine ((BigFppfOver.toScheme B S hS).obj
      U₀)]

/-- `Γ(U₀, 𝒪)` as a `Γ(W₀, 𝒪)`-module, placed in degree `0`. -/
def pushedRing (uw : U₀ ⟶ W₀) : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S
    hS).obj W₀, ⊤)) :=
  (DerivedCategory.singleFunctor _ 0).obj ((ModuleCat.restrictScalars.{u, u, u}
    (representedAffineCommRingCatHom B S hS uw).hom).obj
      (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) Γ((BigFppfOver.toScheme B S hS).obj
          U₀, ⊤)))

/-- **`R(uw)_*𝒪_U ≅ Φ_R(A[0])`** for a morphism `uw : U₀ ⟶ W₀` of affine objects, `A = Γ(U₀, 𝒪)`
read over `R = Γ(W₀, 𝒪)` (the affine pushforward: AxiomMath's `isIso_representedAffineTransportUnit`
and `representedAffineDerivedAssociatedSingleUnitIso`, as in the proof of AxiomMath's
`hasFiniteTorDimension_derivedPushforward_structureDerived_representedSpaceMap`). -/
def pushStructureIso (uw : U₀ ⟶ W₀) :
    (representedAffineDerivedAssociated B S hS W₀).obj (pushedRing uw) ≅
      (smallEtaleDerivedModulePushforward B S hS (representedSpaceMap B S hS uw)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (structureModule ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩)) :=
  have hg : IsAffineHom B S hS (representedSpaceMap B S hS uw).hom :=
    isAffineHom_of_isAffineSpace B S hS _ (isAffineSpace_yoneda B S hS U₀ inferInstance)
      (isAffineSpace_yoneda B S hS W₀ inferInstance)
  have hT := isIso_representedAffineTransportUnit B S hS uw hg
    ((DerivedCategory.singleFunctor
        (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)) 0).obj
      (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)))
  (representedAffineDerivedAssociated B S hS W₀).mapIso
      (((ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS
          uw).hom).mapDerivedCategorySingleFunctor 0).app
          _).symm ≪≫
    @asIso _ _ _ _ (representedAffineTransportUnit B S hS uw _) hT ≪≫
    (smallEtaleDerivedModulePushforward B S hS (representedSpaceMap B S hS uw)).mapIso
      (representedAffineDerivedAssociatedSingleUnitIso B S hS U₀ 0)

end Push

/-! ### The affine case of Lemma 7.20, (1) ⟹ (3) -/

section Main

open CochainComplex.DerivedExtensionScalars

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The ring map `Γ(W₀) ⟶ Γ(U₀)` of the statement (`appLE ⊤ ⊤`) is `appTop`. -/
theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_top = f.appTop := by
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

/-- The source of `θ` at `𝒪_U`, as an object of `D(𝒪_V)`. -/
theorem theta_source_eq {U₀ V₀ W₀ : BigFppfOver B S hS}
    (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    (hU : IsQcqs (Space.representedSpace U₀))
    (hV : IsQcqs (Space.representedSpace V₀))
    (hW : IsQcqs (Space.representedSpace W₀)) :
    (ObjectProperty.ι _).obj
      ((dqcPullPushData.push
        (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map uw)) :
          (⟨Space.representedSpace U₀, hU⟩ : Sp B S hS) ⟶ ⟨Space.representedSpace W₀,
              hW⟩) ⋙
        dqcPullPushData.pull
        (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map vw)) :
          (⟨Space.representedSpace V₀, hV⟩ : Sp B S hS) ⟶ ⟨Space.representedSpace W₀,
              hW⟩)).obj
        (structureQc _)) =
    (AlgebraicSpace.pull (representedSpaceMap B S hS vw)).obj
      ((AlgebraicSpace.push (representedSpaceMap B S hS uw)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (structureModule ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩))) :=
  congrArg (fun E ↦ (AlgebraicSpace.pull (representedSpaceMap B S hS vw)).obj
    ((AlgebraicSpace.push (representedSpaceMap B S hS uw)).obj E)) (structureQc_obj _)

/-- The target of `θ` at `𝒪_U`, as an object of `D(𝒪_V)`. -/
theorem theta_target_eq {U₀ V₀ : BigFppfOver B S hS}
    (hU : IsQcqs (Space.representedSpace U₀))
    (hV : IsQcqs (Space.representedSpace V₀)) {X' : Sp B S hS}
    (p' : X' ⟶ ⟨Space.representedSpace V₀, hV⟩)
    (q' : X' ⟶ ⟨Space.representedSpace U₀, hU⟩) :
    (ObjectProperty.ι _).obj
        ((dqcPullPushData.pull q' ⋙
          dqcPullPushData.push p').obj
            (structureQc _)) =
      (AlgebraicSpace.push p'.hom).obj ((AlgebraicSpace.pull q'.hom).obj
        (IntegralTransform.structureObj _)) :=
  congrArg (fun E ↦ (AlgebraicSpace.push p'.hom).obj ((AlgebraicSpace.pull q'.hom).obj E))
    (structureQc_obj _)

/-- **The geometric step of the affine case** (Lipman, Lemma 3.10.3.1): if the source and the
target of `θ` at `𝒪_U` are isomorphic, then `Hⁱ(A[0] ⊗ᴸ_R C) = 0` for `i < 0`.  The target
`Rp'_* L(q')^*𝒪_U ≅ Rp'_*𝒪_{X'}` has no
cohomology in negative degrees (`Rp'_*` is left t-exact, AxiomMath's
`isGE_derivedModulePushforward_obj_of_isGE`), and the source is
`L(vw)^* R(uw)_*𝒪_U ≅ L(vw)^* Φ_R(A[0]) ≅ Φ_C(A[0] ⊗ᴸ_R C)` (`pushStructureIso`, AxiomMath's
`representedAffineDerivedBaseChangeIso`); `Φ_C` reflects the vanishing of cohomology. -/
theorem isZero_homology_of_iso {U₀ V₀ W₀ : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)]
    (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀) {X' : AlgebraicSpaces B S hS}
    (p' : X' ⟶ Space.representedSpace V₀) (q' : X' ⟶ Space.representedSpace U₀)
    (e : (AlgebraicSpace.pull (representedSpaceMap B S hS vw)).obj
        ((AlgebraicSpace.push (representedSpaceMap B S hS uw)).obj
          ((DerivedCategory.singleFunctor _ 0).obj
            (structureModule ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩))) ≅
      (AlgebraicSpace.push p').obj
        ((AlgebraicSpace.pull q').obj (IntegralTransform.structureObj _)))
    (i : ℕ) (hi : 0 < i) :
    IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤)) (-(i : ℤ))).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (representedAffineCommRingCatHom B S hS vw).hom).functor.obj (pushedRing uw))) := by
  have hq : ((AlgebraicSpace.pull q').obj (IntegralTransform.structureObj _)).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso (smallEtaleDerivedModulePullbackUnitIso q').symm 0
  have ht :
    ((AlgebraicSpace.push p').obj
      ((AlgebraicSpace.pull q').obj (IntegralTransform.structureObj _))).IsGE 0 :=
    isGE_derivedModulePushforward_obj_of_isGE B S hS p' _ 0 hq
  let e₂ : (representedAffineDerivedAssociated B S hS V₀).obj
      ((totalDerivedExtensionScalars.{u, u, u}
        (representedAffineCommRingCatHom B S hS vw).hom).functor.obj (pushedRing uw)) ≅
      (AlgebraicSpace.pull (representedSpaceMap B S hS vw)).obj
        ((AlgebraicSpace.push (representedSpaceMap B S hS uw)).obj
          ((DerivedCategory.singleFunctor _ 0).obj
            (structureModule ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩))) :=
    ((representedAffineDerivedBaseChangeIso B S hS vw).app (pushedRing uw)).symm ≪≫
      (AlgebraicSpace.pull (representedSpaceMap B S hS vw)).mapIso (pushStructureIso uw)
  have hge := DerivedCategory.TStructure.t.isGE_of_iso (e₂ ≪≫ e).symm 0
  have hz := DerivedCategory.isZero_of_isGE _ 0 (-(i : ℤ)) (by lia) (hX := hge)
  have e₄ := ((representedAffineAssociated B S hS V₀).mapDerivedCategoryHomologyIso
    (-(i : ℤ))).app ((totalDerivedExtensionScalars.{u, u, u}
        (representedAffineCommRingCatHom B S hS vw).hom).functor.obj (pushedRing uw))
  exact (isZero_representedAffineAssociated_obj_iff B S hS _ _).1 (e₄.isZero_iff.1 hz)

/-- **The affine case of Lemma 7.20, (1) ⟹ (3)** (`lem:characterize_tor-independence`; Lipman, Lemma
3.10.3.1).  If `θ` is invertible at `𝒪_U`, then `Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for `i > 0`
(`isZero_homology_of_iso`, `torIndependent_of_isZero_homology`). -/
theorem torIndependent_of_thetaIsoAtStructure :
    ∀ {U₀ V₀ W₀ : BigFppfOver B S hS}
      [IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)]
      [IsAffine ((BigFppfOver.toScheme B S hS).obj U₀)]
      [IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)]
      (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
      (hU : IsQcqs (Space.representedSpace U₀))
      (hV : IsQcqs (Space.representedSpace V₀))
      (hW : IsQcqs (Space.representedSpace W₀))
      (pu : (⟨Space.representedSpace U₀, hU⟩ : Sp B S hS) ⟶
        ⟨Space.representedSpace W₀, hW⟩)
      (qv : (⟨Space.representedSpace V₀, hV⟩ : Sp B S hS) ⟶
        ⟨Space.representedSpace W₀, hW⟩)
      (_hpu : pu.hom.hom = yoneda.map uw) (_hqv : qv.hom.hom = yoneda.map vw) {X' : Sp B S hS}
      (p' : X' ⟶ ⟨Space.representedSpace V₀, hV⟩)
      (q' : X' ⟶ ⟨Space.representedSpace U₀, hU⟩)
      (sq : IsPullback q'.hom p'.hom pu.hom qv.hom),
      ThetaIsoAtStructure sq →
      letI : Algebra Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) :=
        (((BigFppfOver.toScheme B S hS).map uw).appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Algebra Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤) :=
        (((BigFppfOver.toScheme B S hS).map vw).appLE ⊤ ⊤ le_top).hom.toAlgebra
      Algebra.TorIndependent Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤) := by
  intro U₀ V₀ W₀ _ _ _ uw vw hU hV hW pu qv hpu hqv X' p' q' sq hθ
  rw [thetaIsoAtStructure_iff] at hθ
  obtain rfl : pu = ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map uw)) :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hpu)
  obtain rfl : qv = ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map vw)) :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hqv)
  have e := eqToIso (theta_source_eq uw vw hU hV hW).symm ≪≫
    (ObjectProperty.ι _).mapIso (@asIso _ _ _ _ _ hθ) ≪≫ eqToIso (theta_target_eq hU hV p' q')
  have h := torIndependent_of_isZero_homology (representedAffineCommRingCatHom B S hS uw).hom
    (representedAffineCommRingCatHom B S hS vw).hom
    (isZero_homology_of_iso uw vw p'.hom q'.hom e)
  exact torIndependent_congr (congrArg CommRingCat.Hom.hom (appLE_top_top _).symm)
    (congrArg CommRingCat.Hom.hom (appLE_top_top _).symm) h

end Main

end DCAG.Mates
