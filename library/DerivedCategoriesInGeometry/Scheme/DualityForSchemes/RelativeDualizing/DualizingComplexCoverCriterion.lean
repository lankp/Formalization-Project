/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexCoverCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexAffineCover
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import SchemeTheory.CohomologyOfSchemes.Coherence

/-!
# Dualizing complexes on an affine open cover

A complex on a locally Noetherian scheme is a dualizing complex if and only if it is given by
dualizing complexes over the rings of sections on the members of one affine open cover.

## Main definitions

* `DCAG.AffineTilde.tildeIsoSpecRestrictIso`, `DCAG.AffineTilde.tildeIsoSpecRestrictDerivedIso`:
  the restriction of the sheaf of a module on `U` to an affine open `V` in `U`.

## Main results

* `DCAG.Duality.hasDualizingModelOn_basicOpen`: the property passes to basic opens.
* `DCAG.Duality.hasDualizingModelOn_of_span_basicOpen`: the property descends from basic opens that
  cover.
* `DCAG.Duality.isDualizingComplex_iff_exists_affineOpenCover`: the equivalence, [Stacks, Tag
  0A86].

## References

* [Stacks Project, Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)
* [Stacks Project, Tag 0A7H](https://stacks.math.columbia.edu/tag/0A7H)
* [Stacks Project, Tag 0A86](https://stacks.math.columbia.edu/tag/0A86)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.CoherentTFAE
open DCAG.PseudoCoherence (localizationAwayFunctorAux)

universe u w

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.IsAffineOpen

variable {X : Scheme.{u}}

/-- The inclusion of affine opens `V ≤ U` is the map on spectra of the restriction of sections. -/
theorem homOfLE_isoSpec_hom {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hle : V ≤ U) :
    X.homOfLE hle ≫ hU.isoSpec.hom =
      hV.isoSpec.hom ≫ Spec.map (X.presheaf.map (homOfLE hle).op) := by
  have h := hU.map_fromSpec hV (homOfLE hle).op
  rw [IsAffineOpen.fromSpec, IsAffineOpen.fromSpec, ← X.homOfLE_ι hle] at h
  have h2 : Spec.map (X.presheaf.map (homOfLE hle).op) ≫ hU.isoSpec.inv =
      hV.isoSpec.inv ≫ X.homOfLE hle := by
    rw [← cancel_mono U.ι]
    simpa only [Category.assoc] using h
  rw [← Iso.eq_comp_inv, Category.assoc, h2, Iso.hom_inv_id_assoc]

/-- Restriction along `U ≅ Spec Γ(X, U)` and then along its inverse is the identity. -/
def restrictIsoSpecCompIso {U : X.Opens} (hU : IsAffineOpen U) :
    Scheme.Modules.restrictFunctor hU.isoSpec.hom ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.inv ≅
      𝟭 (Spec Γ(X, U)).Modules :=
  (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv hU.isoSpec.hom).symm ≪≫
    Scheme.Modules.restrictFunctorCongr hU.isoSpec.inv_hom_id ≪≫
    Scheme.Modules.restrictFunctorId

/-- Restriction along the inverse of `U ≅ Spec Γ(X, U)` and then along it is the identity. -/
def restrictIsoSpecInvCompIso {U : X.Opens} (hU : IsAffineOpen U) :
    Scheme.Modules.restrictFunctor hU.isoSpec.inv ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom ≅
      𝟭 U.toScheme.Modules :=
  (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.isoSpec.inv).symm ≪≫
    Scheme.Modules.restrictFunctorCongr hU.isoSpec.hom_inv_id ≪≫
    Scheme.Modules.restrictFunctorId

end AlgebraicGeometry.IsAffineOpen

namespace DCAG.AffineTilde

variable {X : Scheme.{u}}

/-- For affine opens `V ≤ U` and a `Γ(X, U)`-module `M`, the restriction to `V` of the sheaf of `M`
on `U` is the sheaf of `Γ(X, V) ⊗ M`. -/
def tildeIsoSpecRestrictIso {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hle : V ≤ U) [IsOpenImmersion (Spec.map (X.presheaf.map (homOfLE hle).op))] :
    (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) ⋙
        Scheme.Modules.restrictFunctor (X.homOfLE hle) ≅
      ModuleCat.extendScalars (X.presheaf.map (homOfLE hle).op).hom ⋙
        (tilde.functor Γ(X, V) ⋙ Scheme.Modules.restrictFunctor hV.isoSpec.hom) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((Scheme.Modules.restrictFunctorComp (X.homOfLE hle) hU.isoSpec.hom).symm ≪≫
        Scheme.Modules.restrictFunctorCongr (hU.homOfLE_isoSpec_hom hV hle) ≪≫
        Scheme.Modules.restrictFunctorComp hV.isoSpec.hom
          (Spec.map (X.presheaf.map (homOfLE hle).op))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tildeRestrictIso (X.presheaf.map (homOfLE hle).op)) _ ≪≫
    Functor.associator _ _ _

/-- The isomorphism `tildeIsoSpecRestrictIso` on derived categories, if extension of scalars to
`Γ(X, V)` is exact. -/
def tildeIsoSpecRestrictDerivedIso {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hle : V ≤ U) [IsOpenImmersion (Spec.map (X.presheaf.map (homOfLE hle).op))]
    [PreservesFiniteLimits (ModuleCat.extendScalars (X.presheaf.map (homOfLE hle).op).hom)] :
    (tilde.functor Γ(X, U) ⋙
          Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory ⋙
        (Scheme.Modules.restrictFunctor (X.homOfLE hle)).mapDerivedCategory ≅
      (ModuleCat.extendScalars
          (X.presheaf.map (homOfLE hle).op).hom).mapDerivedCategory ⋙
        (tilde.functor Γ(X, V) ⋙
          Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory :=
  Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (tildeIsoSpecRestrictIso hU hV hle) ≪≫
    (Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _)).symm

/-- The complex of sheaves on `U` of a complex over `Γ(X, U)`, transported to `Spec Γ(X, U)`. -/
def tildeIsoSpecCancelIso {U : X.Opens} (hU : IsAffineOpen U) :
    (tilde.functor Γ(X, U) ⋙
          Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory ⋙
        (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapDerivedCategory ≅
      (tilde.functor Γ(X, U)).mapDerivedCategory :=
  Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ hU.restrictIsoSpecCompIso ≪≫ Functor.rightUnitor _)

end DCAG.AffineTilde

namespace DCAG.Duality

variable {X : Scheme.{u}}

/-- Extension of scalars to a localization is exact. -/
private theorem preservesFiniteLimits_extendScalars_algebraMap_of_isLocalization
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R) [IsLocalization M S] :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)) :=
  ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S M))

/-- Extension of scalars to the sections over a basic open is exact. -/
theorem preservesFiniteLimits_extendScalars_algebraMap_basicOpen (V : X.affineOpens)
    (f : Γ(X, V.1)) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u}
      (algebraMap Γ(X, V.1) Γ(X, X.basicOpen f))) :=
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  preservesFiniteLimits_extendScalars_algebraMap_of_isLocalization (Submonoid.powers f)

/-- Extension of scalars along the restriction of sections to a basic open is exact. -/
theorem preservesFiniteLimits_extendScalars_basicOpen (V : X.affineOpens) (f : Γ(X, V.1)) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u}
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom) :=
  preservesFiniteLimits_extendScalars_algebraMap_basicOpen V f

/-- Extension of scalars to the localization away from a section is exact. -/
theorem preservesFiniteLimits_extendScalars_localizationAway (V : X.affineOpens)
    (f : Γ(X, V.1)) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u}
      (algebraMap Γ(X, V.1) (Localization.Away f))) :=
  preservesFiniteLimits_extendScalars_algebraMap_of_isLocalization (Submonoid.powers f)

/-- The restriction of sections to a basic open is an open immersion on spectra. -/
theorem isOpenImmersion_specMap_basicOpen (V : X.affineOpens) (f : Γ(X, V.1)) :
    IsOpenImmersion (Spec.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op)) :=
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  AlgebraicGeometry.IsOpenImmersion.of_isLocalization
    (R := Γ(X, V.1)) (S := Γ(X, X.basicOpen f)) f

variable [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]

omit [HasDerivedCategory.{w} X.Modules] in
/-- For a dualizing complex `ω` over `Γ(X, U)`, its extension of scalars to `Γ(X, D(f))` is a
dualizing complex ([Stacks, Tag 0A7G]). -/
theorem isDualizingComplex_extendScalars_basicOpen (V : X.affineOpens) (f : Γ(X, V.1))
    (ω : DerivedCategory (ModuleCat.{u} Γ(X, V.1)))
    (hω : letI : IsNoetherianRing Γ(X, V.1) := IsLocallyNoetherian.component_noetherian V
      Dualizing.IsDualizingComplex ω) :
    letI := preservesFiniteLimits_extendScalars_basicOpen V f
    letI : IsNoetherianRing Γ(X, X.basicOpen f) :=
      IsLocallyNoetherian.component_noetherian ⟨X.basicOpen f, V.2.basicOpen f⟩
    Dualizing.IsDualizingComplex
      ((ModuleCat.extendScalars
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom).mapDerivedCategory.obj ω) := by
  let := preservesFiniteLimits_extendScalars_basicOpen V f
  have : IsNoetherianRing Γ(X, V.1) := IsLocallyNoetherian.component_noetherian V
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  exact Dualizing.isDualizingComplex_extendScalars_of_isLocalization (Submonoid.powers f) ω hω

omit [IsLocallyNoetherian X] in
/-- If `ω` over `Γ(X, U)` gives `K` on `U`, its extension of scalars to `Γ(X, D(f))` gives `K` on
`D(f)`. -/
theorem nonempty_iso_extendScalars_basicOpen {K : DerivedCategory X.Modules} (V : X.affineOpens)
    (f : Γ(X, V.1)) (ω : DerivedCategory (ModuleCat.{u} Γ(X, V.1)))
    (e : (Scheme.Modules.restrictFunctor V.1.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, V.1) ⋙
        Scheme.Modules.restrictFunctor V.2.isoSpec.hom).mapDerivedCategory.obj ω) :
    letI := preservesFiniteLimits_extendScalars_basicOpen V f
    Nonempty ((Scheme.Modules.restrictFunctor (X.basicOpen f).ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, X.basicOpen f) ⋙
          Scheme.Modules.restrictFunctor (V.2.basicOpen f).isoSpec.hom).mapDerivedCategory.obj
        ((ModuleCat.extendScalars
          (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom).mapDerivedCategory.obj ω)) := by
  let := preservesFiniteLimits_extendScalars_basicOpen V f
  let := isOpenImmersion_specMap_basicOpen V f
  let eres : (Scheme.Modules.restrictFunctor V.1.ι).mapDerivedCategory ⋙
      (Scheme.Modules.restrictFunctor (X.homOfLE (X.basicOpen_le f))).mapDerivedCategory ≅
      (Scheme.Modules.restrictFunctor (X.basicOpen f).ι).mapDerivedCategory :=
    Dualizing.mapDerivedCategoryCompNatIso _ _ _
      ((Scheme.Modules.restrictFunctorComp (X.homOfLE (X.basicOpen_le f)) V.1.ι).symm ≪≫
        Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι (X.basicOpen_le f)))
  exact ⟨(eres.app K).symm ≪≫
    (Scheme.Modules.restrictFunctor
      (X.homOfLE (X.basicOpen_le f))).mapDerivedCategory.mapIso e ≪≫
    (DCAG.AffineTilde.tildeIsoSpecRestrictDerivedIso V.2 (V.2.basicOpen f)
      (X.basicOpen_le f)).app ω⟩

/-- A complex that is given by a dualizing complex on `U` is so on the basic opens of `U`. -/
theorem hasDualizingModelOn_basicOpen {K : DerivedCategory X.Modules} (V : X.affineOpens)
    (f : Γ(X, V.1)) (h : HasDualizingModelOn K V.1 V.2) :
    HasDualizingModelOn K (X.affineBasicOpen f).1 (X.affineBasicOpen f).2 := by
  let := preservesFiniteLimits_extendScalars_basicOpen V f
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  exact ⟨(ModuleCat.extendScalars
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom).mapDerivedCategory.obj ω,
    isDualizingComplex_extendScalars_basicOpen V f ω hω,
    nonempty_iso_extendScalars_basicOpen V f ω e⟩

omit [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules] in
/-- That a sheaf is given by a finite module on an affine open depends only on the open. -/
theorem isFiniteTildeOn_congr {F : X.Modules} {W W' : X.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (e : W = W') (h : IsFiniteTildeOn F W hW) :
    IsFiniteTildeOn F W' hW' := by
  subst e
  exact h

/-- A complex that is given by dualizing complexes on an affine open cover has quasi-coherent
cohomology. -/
theorem isQuasicoherent_homology_of_hasDualizingModelOn_cover {K : DerivedCategory X.Modules}
    {ι : Type*} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h : ∀ i, HasDualizingModelOn K (U i) (hU i)) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent := by
  have hc : TopologicalSpace.IsOpenCover
      (fun V : {V : X.affineOpens // ∃ j, U j = V.1} ↦ V.1.1) := by
    refine top_le_iff.mp ?_
    rw [← hcov]
    exact iSup_le fun j ↦ le_iSup_of_le ⟨⟨U j, hU j⟩, j, rfl⟩ le_rfl
  refine isQuasicoherent_of_cover_isFiniteTildeOn _ _ hc (fun V ↦ V.1.2) fun V ↦ ?_
  obtain ⟨j, hj⟩ := V.2
  exact isFiniteTildeOn_congr (hU j) V.1.2 hj
    (isFiniteTildeOn_homology_of_hasDualizingModelOn (h j) i)

omit [IsLocallyNoetherian X] in
/-- The restriction along an open immersion of a complex with quasi-coherent cohomology has
quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_restrictFunctor {Y : Scheme.{u}} (g : Y ⟶ X)
    [IsOpenImmersion g] {E : DerivedCategory X.Modules}
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj E)).IsQuasicoherent := by
  refine (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    ((Dualizing.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor g) i).app E).symm ?_
  have := hE i
  change ((Scheme.Modules.restrictFunctor g).obj
    ((DerivedCategory.homologyFunctor X.Modules i).obj E)).IsQuasicoherent
  infer_instance

omit [IsLocallyNoetherian X] in
/-- A complex with quasi-coherent cohomology is given on an affine open `U` by a complex over `Γ(X,
U)`. -/
theorem exists_nonempty_iso_tilde_of_isQuasicoherent {K : DerivedCategory X.Modules}
    {U : X.Opens} (hU : IsAffineOpen U)
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent) :
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)),
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
        (tilde.functor Γ(X, U) ⋙
          Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω) := by
  obtain ⟨ω, ⟨e⟩⟩ := AlgebraicGeometry.exists_iso_tilde_mapDerivedCategory Γ(X, U)
    ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapDerivedCategory.obj
      ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K))
    (fun n ↦ isQuasicoherent_homology_restrictFunctor hU.isoSpec.inv
      (isQuasicoherent_homology_restrictFunctor U.ι hqc) n)
  let ecancel : (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapDerivedCategory ⋙
      (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory ≅
      𝟭 (DerivedCategory U.toScheme.Modules) :=
    Dualizing.mapDerivedCategoryCompNatIso _ _ _ hU.restrictIsoSpecInvCompIso ≪≫
      DCAG.Homology.mapDerivedCategoryIdIso (C₁ := _)
  exact ⟨ω, ⟨(ecancel.app _).symm ≪≫
    (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.mapIso e.symm ≪≫
    (Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _)).app ω⟩⟩

omit [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules] in
/-- Two complexes over `Γ(X, U)` with isomorphic complexes of sheaves are isomorphic. -/
theorem nonempty_iso_of_nonempty_iso_tilde {U : X.Opens} (hU : IsAffineOpen U)
    {E : DerivedCategory U.toScheme.Modules}
    {ω ω' : DerivedCategory (ModuleCat.{u} Γ(X, U))}
    (e : E ≅ (tilde.functor Γ(X, U) ⋙
      Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)
    (e' : E ≅ (tilde.functor Γ(X, U) ⋙
      Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω') :
    Nonempty (ω ≅ ω') :=
  ⟨(AlgebraicGeometry.tildeMapDerivedCategoryFullyFaithful Γ(X, U)).preimageIso
    (((DCAG.AffineTilde.tildeIsoSpecCancelIso hU).app ω).symm ≪≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapDerivedCategory.mapIso
        (e.symm ≪≫ e') ≪≫
      (DCAG.AffineTilde.tildeIsoSpecCancelIso hU).app ω')⟩

/-- A complex with quasi-coherent cohomology that is given by dualizing complexes on basic opens
that cover `U` is given by one on `U` ([Stacks, Tag 0A7H]). -/
theorem hasDualizingModelOn_of_span_basicOpen {K : DerivedCategory X.Modules}
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent)
    (V : X.affineOpens) (s : Finset Γ(X, V.1))
    (hs : Ideal.span (s : Set Γ(X, V.1)) = ⊤)
    (h : ∀ f : s, HasDualizingModelOn K (X.affineBasicOpen f.1).1
      (X.affineBasicOpen f.1).2) :
    HasDualizingModelOn K V.1 V.2 := by
  have hA : IsNoetherianRing Γ(X, V.1) := IsLocallyNoetherian.component_noetherian V
  obtain ⟨ω, ⟨eω⟩⟩ := exists_nonempty_iso_tilde_of_isQuasicoherent V.2 hqc
  refine ⟨ω, ?_, ⟨eω⟩⟩
  refine Dualizing.isDualizingComplex_of_localizations (fun f : s ↦ (f : Γ(X, V.1))) ω
    (by simpa using hs) fun f ↦ ?_
  have hW : IsNoetherianRing Γ(X, X.basicOpen (f : Γ(X, V.1))) :=
    IsLocallyNoetherian.component_noetherian
      ⟨X.basicOpen (f : Γ(X, V.1)), V.2.basicOpen _⟩
  have hLoc : IsLocalization.Away (f : Γ(X, V.1)) Γ(X, X.basicOpen (f : Γ(X, V.1))) :=
    V.2.isLocalization_basicOpen _
  let := preservesFiniteLimits_extendScalars_algebraMap_basicOpen V (f : Γ(X, V.1))
  let := preservesFiniteLimits_extendScalars_localizationAway V (f : Γ(X, V.1))
  obtain ⟨ωf, hωf, ⟨ef⟩⟩ := h f
  obtain ⟨e'⟩ := nonempty_iso_extendScalars_basicOpen V (f : Γ(X, V.1)) ω eω
  obtain ⟨eiso⟩ := nonempty_iso_of_nonempty_iso_tilde (V.2.basicOpen (f : Γ(X, V.1))) e' ef
  exact Dualizing.isDualizingComplex_localizationAway_of_extendScalars
    (B := Γ(X, X.basicOpen (f : Γ(X, V.1)))) (f : Γ(X, V.1)) ω
    (Dualizing.isDualizingComplex_of_iso eiso.symm hωf)

/-- A complex that is given by dualizing complexes on the members of an affine open cover is a
dualizing complex. -/
theorem isDualizingComplex_of_hasDualizingModelOn_cover {K : DerivedCategory X.Modules}
    {ι : Type*} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h : ∀ i, HasDualizingModelOn K (U i) (hU i)) :
    IsDualizingComplex K :=
  isDualizingComplex_of_affineOpenCover
    (fun W f hW ↦ hasDualizingModelOn_basicOpen W f hW)
    (fun W t ht hW ↦ hasDualizingModelOn_of_span_basicOpen
      (isQuasicoherent_homology_of_hasDualizingModelOn_cover U hU hcov h) W t ht hW)
    U hU hcov h

/-- **Stacks Project, Tag 0A86.** An object of `D(𝒪_X)`, for `X` locally Noetherian, is a dualizing
complex if and only if it is given by dualizing complexes on the members of an affine open cover.
-/
@[stacks 0A86]
theorem isDualizingComplex_iff_exists_affineOpenCover {K : DerivedCategory X.Modules} :
    IsDualizingComplex K ↔
      ∃ (ι : Type u) (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)),
        (⨆ i, U i = ⊤) ∧ ∀ i, HasDualizingModelOn K (U i) (hU i) :=
  ⟨fun hK ↦ ⟨X.affineOpens, fun W ↦ W.1, fun W ↦ W.2, iSup_affineOpens_eq_top X,
      fun W ↦ hK W.1 W.2⟩,
    fun ⟨_, U, hU, hcov, h⟩ ↦ isDualizingComplex_of_hasDualizingModelOn_cover U hU hcov h⟩

end DCAG.Duality
