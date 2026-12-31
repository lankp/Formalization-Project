/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePseudoCoherentSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.HasFiniteTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineTorAmplitude
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactnessGeneral
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.PseudoCoherentNakayama
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.Affine
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.TorAmplitude

/-!
# Bounded Tor-amplitude on an affine object of the site

Let `U` be an affine object of the big fppf site with ring `R` and `E ∈ D_qc(h_U)` pseudo-coherent.
The object `E` has Tor-amplitude in `[n, ∞)` if and only if `RΓ(E) ∈ D(R)` has.  If `E` has
cohomology in degrees `≥ n` only and its pullback along a flat morphism `g : U' ⟶ U` of affine
objects has Tor-amplitude in `[n, ∞)`, then every point in the image of `g` has a basic open
neighborhood on which `E` is perfect of Tor-amplitude in `[n, ∞)`.

## Main results

* `hasTorAmplitudeGE_iff_exists_hasFlatRepresentative_sections`: Tor-amplitude of `E` and of
  `RΓ(E)`.
* `hasTorAmplitudeGE_pull_of_flat`: Tor-amplitude in `[n, ∞)` is preserved by flat pullback.
* `exists_basicOpen_isPerfect_of_hasTorAmplitudeGE`: the basic open neighborhoods
  ([Nee23, Lemma 5.14], on an affine scheme).

## References

* [Nee23], Lemma 5.14.
* [Stacks Project, Tag 08E9](https://stacks.math.columbia.edu/tag/08E9).

## Tags

Tor-amplitude, perfect complex, pseudo-coherent, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  CochainComplex.DerivedExtensionScalars DCAG DCAG.Perfect
  DCAG.SheafOfModules

namespace DCAG.Perfectness

universe u

attribute [-instance] SheafOfModules.hasBinBiprod
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]
  (E : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
    (isAlgebraicSpace_yoneda B S hS U)))
  (hEq : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E)

/-- Tor-amplitude in `[n, ∞)` of an object of `D(𝒪_X)`, for the derived tensor product of the small
étale site of the algebraic space `X` ([Stacks, Tag 08FZ]).  It is an abbreviation, so that the
lemmas of AxiomMath on Tor-amplitude apply to it. -/
abbrev HasTorAmplitudeGE (X : AlgebraicSpaces B S hS)
    (E : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS X.1 X.2)) (n : ℤ) : Prop :=
  DerivedTensorProduct.HasTorAmplitudeGE.{u + 1, u, u, u + 1}
    (smallEtaleDerivedTensorProduct B S hS X) E n

/-- Tor-amplitude in `[n, ∞)` is invariant under isomorphism. -/
theorem HasTorAmplitudeGE.of_iso {X : AlgebraicSpaces B S hS}
    {E E' : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS X.1 X.2)} {n : ℤ}
    (h : HasTorAmplitudeGE B S hS X E n) (e : E ≅ E') : HasTorAmplitudeGE B S hS X E' n :=
  DerivedTensorProduct.HasTorAmplitudeGE.of_iso.{u + 1, u, u, u + 1} h e.symm

/-- Tor-amplitude in `[n, ∞)` implies Tor-amplitude in `[m, ∞)` for `m ≤ n`. -/
theorem HasTorAmplitudeGE.mono {X : AlgebraicSpaces B S hS}
    {E : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS X.1 X.2)} {m n : ℤ}
    (h : HasTorAmplitudeGE B S hS X E n) (hmn : m ≤ n) : HasTorAmplitudeGE B S hS X E m :=
  fun F i hi ↦ h F i (hi.trans_le hmn)

include hEq

/-- The sections of a pseudo-coherent object of `D_qc(h_U)` are pseudo-coherent
([Stacks, Tag 08E7]). -/
theorem isPseudoCoherent_sections (hE : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherent E) :
    PseudoCoherence.IsPseudoCoherent ((representedAffineDerivedSections B S hS U).obj E) :=
  (PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective.{u, u} _ 0).1.2
    fun m ↦ isPseudoCoherentFrom_representedAffineDerivedSections_obj B S hS U E hEq m
      ((RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).1 hE m)

/-- The sections of the pullback of `E` along `g : U' ⟶ U` are `RΓ(E) ⊗^L_R R'`. -/
theorem nonempty_sections_pull_iso (g : U' ⟶ U) :
    Nonempty ((representedAffineDerivedSections B S hS U').obj
        ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E) ≅
      (representedAffineDerivedExtension B S hS g).functor.obj
        ((representedAffineDerivedSections B S hS U).obj E)) :=
  ⟨(representedAffineDerivedSections B S hS U').mapIso
    (representedAffinePullIso B S hS g E hEq) ≪≫
    (asIso ((representedAffineDerivedAdjunction B S hS U').unit.app _)).symm⟩

/-- **Tor-amplitude on an affine object** ([Stacks, Tag 08E9]): let `E ∈ D_qc(h_U)` have
pseudo-coherent `RΓ(E)`.  Then `E` has Tor-amplitude in `[n, ∞)` if and only if `RΓ(E)` has
Tor-amplitude in `[n, c]` for some `c`. -/
theorem hasTorAmplitudeGE_iff_exists_hasFlatRepresentative_sections
    (hK : PseudoCoherence.IsPseudoCoherent ((representedAffineDerivedSections B S hS U).obj E))
    (n : ℤ) : HasTorAmplitudeGE B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E n ↔
      ∃ c, HasFlatRepresentative.{u, u}
        ((representedAffineDerivedSections B S hS U).obj E) n c := by
  let Φ := representedAffineDerivedAssociated B S hS U
  let K := (representedAffineDerivedSections B S hS U).obj E
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hEq
  let e : Φ.obj K ≅ E := asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E)
  have key (c : ℤ) := (hasTorAmplitude_representedAffineDerivedAssociated_iff B S hS U K n c).trans
    (TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative _ K n c)
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ HasTorAmplitudeGE.of_iso B S hS
    (DerivedTensorProduct.hasTorAmplitudeGE_of_hasTorAmplitude.{u + 1, u, u, u + 1}
      _ _ n c ((key c).2 hc)) e⟩
  obtain ⟨F, ⟨b, hb⟩, -, ⟨i⟩⟩ :=
    (PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective.{u, u}
      K 0).2.1.1 hK
  have hKb : K.IsLE b := by
    have : (DerivedCategory.Q.obj F).IsLE b := (DerivedCategory.isLE_Q_obj_iff F b).2 inferInstance
    exact DerivedCategory.TStructure.t.isLE_of_iso i b
  have hΦ : (Φ.obj K).IsLE b :=
    DCAG.Homology.isLE_mapDerivedCategory_obj (representedAffineAssociated B S hS U) K b
  refine ⟨b, (key b).1 fun N j hj ↦ ?_⟩
  rcases not_and_or.1 hj with hj | hj
  · exact h.of_iso B S hS e.symm N j (not_le.1 hj)
  · have := DerivedTensorProduct.isLE_tensor_general.{u + 1, u + 1, u, u}
      (smallEtaleDerivedTensorProduct B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)
      (Φ.obj K) ((DerivedCategory.singleFunctor _ 0).obj N) b 0
    exact DerivedCategory.isZero_of_isLE _ (b + 0) j (by simpa using hj)

omit hEq [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] in
/-- A perfect object on an affine object of the site has Tor-amplitude in `[n, ∞)` for some `n`
([Stacks, Tag 08G8]). -/
theorem exists_hasTorAmplitudeGE_of_isPerfect (hE : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPerfect E) :
    ∃ n, HasTorAmplitudeGE B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E n := by
  obtain ⟨hK, n, hc⟩ := (isPerfect_iff_pseudoCoherent_and_finiteTorDimension.{u, u} _).1.1
    (isPerfect_representedAffineDerivedSections_obj B S hS U E hE)
  exact ⟨n, (hasTorAmplitudeGE_iff_exists_hasFlatRepresentative_sections B S hS E
    (qcohDerived_of_isPerfect B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E hE)
    hK n).2 hc⟩

/-- **Tor-amplitude of a pullback**: for a pseudo-coherent `E ∈ D_qc(h_U)` and `g : U' ⟶ U`, the
pullback `Lg^*E` has Tor-amplitude in `[n, ∞)` if and only if `RΓ(E) ⊗^L_R R'` has Tor-amplitude in
`[n, c]` for some `c`. -/
theorem hasTorAmplitudeGE_pull_iff (hE : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherent E) (g : U' ⟶ U) (n : ℤ) :
    HasTorAmplitudeGE B S hS ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩
        ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E) n ↔
      ∃ c, HasFlatRepresentative.{u, u} ((representedAffineDerivedExtension B S hS g).functor.obj
        ((representedAffineDerivedSections B S hS U).obj E)) n c := by
  have hq : QcohDerived B S hS ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩
      ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E) :=
    derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ (representedSpaceMap B S hS g) E hEq
  obtain ⟨e⟩ := nonempty_sections_pull_iso B S hS E hEq g
  rw [hasTorAmplitudeGE_iff_exists_hasFlatRepresentative_sections B S hS _ hq
    (isPseudoCoherent_sections B S hS _ hq
      (isPseudoCoherent_smallEtaleDerivedModulePullback (representedSpaceMap B S hS g) E hE)) n]
  exact ⟨Exists.imp fun c ↦ TorAmplitude.hasFlatRepresentative_of_iso e,
    Exists.imp fun c ↦ TorAmplitude.hasFlatRepresentative_of_iso e.symm⟩

omit hEq in
/-- The ring map of a flat morphism of affine objects is flat. -/
theorem flat_representedAffineCommRingCatHom (g : U' ⟶ U)
    (hg : Flat ((BigFppfOver.toScheme B S hS).map g)) :
    (representedAffineCommRingCatHom B S hS g).hom.Flat :=
  HasRingHomProperty.appTop (P := @Flat) _ hg

/-- **Flat pullback preserves Tor-amplitude in `[n, ∞)`**, for a pseudo-coherent object of
`D_qc(h_U)` and a flat morphism of affine objects ([Stacks, Tag 066L]). -/
theorem hasTorAmplitudeGE_pull_of_flat (hE : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherent E) (g : U' ⟶ U)
    (hg : Flat ((BigFppfOver.toScheme B S hS).map g)) (n : ℤ)
    (h : HasTorAmplitudeGE B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E n) :
    HasTorAmplitudeGE B S hS ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩
      ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E) n := by
  have hf := flat_representedAffineCommRingCatHom B S hS g hg
  obtain ⟨c, hc⟩ := (hasTorAmplitudeGE_iff_exists_hasFlatRepresentative_sections B S hS E hEq
    (isPseudoCoherent_sections B S hS E hEq hE) n).1 h
  exact (hasTorAmplitudeGE_pull_iff B S hS E hEq hE g n).2 ⟨c,
    TorAmplitude.hasFlatRepresentative_of_iso
    ((RingTheory.TorIndependence.flatDerivedExtensionScalarsIso _ hf).app _).symm
    (TorAmplitude.hasFlatRepresentative_extendScalars hf _ n c hc)⟩

omit hEq in
/-- Tor-amplitude in `[n, ∞)` over the localization `R_s` gives Tor-amplitude in `[n, ∞)` over the
ring of the basic open `D(s)`. -/
theorem exists_hasFlatRepresentative_basicOpen
    (K : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))
    (hK : PseudoCoherence.IsPseudoCoherent K) (n : ℤ) (hn : K.IsGE n)
    (s : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    (hs : ∃ c, HasFlatRepresentative.{u, u} ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap _ (Localization.Away s))).functor.obj K) n c) :
    ∃ c, HasFlatRepresentative.{u, u} ((representedAffineDerivedExtension B S hS
      (openSubHom U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s))).functor.obj K) n c := by
  let i := openSubHom U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)
  let ψ : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) →+* _ :=
    (representedAffineCommRingCatHom B S hS i).hom
  let ℓ : Localization.Away s →+* _ := IsLocalization.Away.lift (S := Localization.Away s) s
    (isUnit_representedAffineCommRingCatHom_openSubHom B S hS s)
  have hi : Flat ((BigFppfOver.toScheme B S hS).map i) := by
    rw [toScheme_map_openSubHom]
    exact inferInstanceAs (Flat (Scheme.Opens.ι _))
  algebraize [ψ, ℓ]
  have : IsScalarTower Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) (Localization.Away s)
      Γ((BigFppfOver.toScheme B S hS).obj (openSub U
        (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)), ⊤) :=
    .of_algebraMap_eq' (IsLocalization.Away.lift_comp _ _).symm
  have := IsLocalization.flat (Localization.Away s) (Submonoid.powers s)
  have : Module.Flat Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj (openSub U
        (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)), ⊤) :=
    flat_representedAffineCommRingCatHom B S hS i hi
  exact hasFlatRepresentative_of_isScalarTower K hK n hn (Localization.Away s) _ hs

/-- **Basic open neighborhoods** ([Nee23, Lemma 5.14], on an affine scheme): let `E ∈ D_qc(h_U)` be
pseudo-coherent with `Hⁱ(E) = 0` for `i < n`, and `g : U' ⟶ U` a flat morphism of affine objects
such that `Lg^*E` has Tor-amplitude in `[n, ∞)`.  For every prime `q` of `Γ(U')` there is
`s ∈ Γ(U)` outside `q ∩ Γ(U)` such that `E` is perfect of Tor-amplitude in `[n, ∞)` on `D(s)`. -/
theorem exists_basicOpen_isPerfect_of_hasTorAmplitudeGE (g : U' ⟶ U)
    (hg : Flat ((BigFppfOver.toScheme B S hS).map g))
    (hE : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherent E) (n : ℤ) (hn : E.IsGE n)
    (h : HasTorAmplitudeGE B S hS ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩
      ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E) n)
    (q : Ideal Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)) [q.IsPrime] :
    ∃ s : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤),
      s ∉ q.comap (representedAffineCommRingCatHom B S hS g).hom ∧
        (smallEtaleRingedSite B S hS
          (yoneda.obj (openSub U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)))
          (isAlgebraicSpace_yoneda B S hS _)).IsPerfect
          ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS
            (openSubHom U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)))).obj E) ∧
        HasTorAmplitudeGE B S hS ⟨yoneda.obj
          (openSub U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)),
            isAlgebraicSpace_yoneda B S hS _⟩
          ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS
            (openSubHom U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)))).obj E) n := by
  let K := (representedAffineDerivedSections B S hS U).obj E
  have hK : PseudoCoherence.IsPseudoCoherent K := isPseudoCoherent_sections B S hS E hEq hE
  have hKn : K.IsGE n := isGE_representedAffineDerivedSections_obj B S hS U E n
  let φ : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) →+*
      Γ((BigFppfOver.toScheme B S hS).obj U', ⊤) := (representedAffineCommRingCatHom B S hS g).hom
  algebraize [φ]
  have : Module.Flat Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj U', ⊤) :=
    flat_representedAffineCommRingCatHom B S hS g hg
  have : q.LiesOver (q.comap φ) := ⟨rfl⟩
  obtain ⟨s, hs, -, hc⟩ := exists_away_isPerfect_of_hasFlatRepresentative K hK n hKn (q.comap φ)
    (hasFlatRepresentative_localization_of_flat K hK n hKn _ q _
      ((hasTorAmplitudeGE_pull_iff B S hS E hEq hE g n).1 h))
  have hD := exists_hasFlatRepresentative_basicOpen B S hS K hK n hKn s hc
  exact ⟨s, hs, isPerfect_pull_of_isPerfect_sections_extension B S hS _ E hEq
    ((isPerfect_iff_pseudoCoherent_and_finiteTorDimension.{u, u} _).1.2
      ⟨DCAG.PseudoCoherence.isPseudoCoherent_totalDerivedExtensionScalars_obj _ hK, n,
        hD⟩),
    (hasTorAmplitudeGE_pull_iff B S hS E hEq hE _ n).2 hD⟩

end DCAG.Perfectness
