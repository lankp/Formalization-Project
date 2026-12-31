/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentGenericFreeChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpaceRationalFunctionChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSupportIrreducible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedSchematicLocus
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# A coherent module is generically free on a reduced Noetherian algebraic space

## Main results

* `AlgebraicGeometry.Space.exists_ne_zero_basis_localizedModule_away`: a finite module over a
  nonzero reduced Noetherian ring is free after inverting some nonzero element.
* `AlgebraicGeometry.Space.exists_isOpenImmersion_isAffine_chart`: a nonempty Noetherian algebraic
  space has a nonempty affine open subscheme.
* `AlgebraicGeometry.Space.exists_isOpenImmersion_isAffine_chart_basis`: on a nonempty reduced
  Noetherian algebraic space, a coherent module is free on a nonempty affine open subscheme.
* `AlgebraicGeometry.Space.exists_basis_restrict`: a basis of the sections over an affine chart
  restricts to a basis over every affine chart that maps to it.

## References

* [Stacks Project, Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)
* [Stacks Project, Tag 07UQ](https://stacks.math.columbia.edu/tag/07UQ)
* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

section Algebra

variable {A R' M N : Type*} [CommRing A] [CommRing R'] [Algebra A R'] [AddCommGroup M]
  [Module A M] [AddCommGroup N] [Module A N] [Module R' N] [IsScalarTower A R' N]

/-- A localization of `M` away from `r` has a basis over a localization of the ring if
`LocalizedModule.Away r M` has one. -/
private theorem nonempty_basis_of_isLocalizedModule_away (r : A) [IsLocalization.Away r R']
    (g : M →ₗ[A] N) [IsLocalizedModule (Submonoid.powers r) g] {ι : Type*}
    (b : Module.Basis ι (Localization.Away r) (LocalizedModule (Submonoid.powers r) M)) :
    Nonempty (Module.Basis ι R' N) := by
  let e : Localization.Away r ≃ₐ[A] R' :=
    IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) R'
  let : Module (Localization.Away r) N := Module.compHom N e.toRingEquiv.toRingHom
  have : IsScalarTower A (Localization.Away r) N := by
    refine IsScalarTower.of_algebraMap_smul fun a n ↦ ?_
    change e.toRingEquiv.toRingHom (algebraMap A (Localization.Away r) a) • n = a • n
    rw [show e.toRingEquiv.toRingHom (algebraMap A (Localization.Away r) a) =
      algebraMap A R' a from e.commutes a, algebraMap_smul]
  let φ : LocalizedModule (Submonoid.powers r) M ≃ₗ[A] N :=
    IsLocalizedModule.iso (Submonoid.powers r) g
  let φ' : LocalizedModule (Submonoid.powers r) M ≃ₗ[Localization.Away r] N :=
    φ.extendScalarsOfIsLocalization (Submonoid.powers r) (Localization.Away r)
  exact ⟨(b.map φ').mapCoeffs e.toRingEquiv fun _ _ ↦ rfl⟩

/-- A finite module over a nonzero reduced Noetherian ring is free of finite rank after inverting
some nonzero element. -/
theorem exists_ne_zero_basis_localizedModule_away (A : Type u) [CommRing A] [Nontrivial A]
    [_root_.IsReduced A] [IsNoetherianRing A] (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] :
    ∃ (r : A) (n : ℕ), r ≠ 0 ∧
      Nonempty (Module.Basis (Fin n) (Localization.Away r)
        (LocalizedModule (Submonoid.powers r) M)) := by
  obtain ⟨p, hp : p ∈ minimalPrimes A⟩ := Ideal.nonempty_minimalPrimes (R := A) (I := ⊥) bot_ne_top
  have hpp : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  have hfield : IsField (Localization.AtPrime p) := by
    have := Ring.KrullDimLE.of_isLocalization p hp (Localization.AtPrime p)
    exact Ring.KrullDimLE.isField_of_isReduced
  let : Field (Localization.AtPrime p) := hfield.toField
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  have : Module.Finite (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    Module.Finite.of_isLocalizedModule p.primeCompl (Rₚ := Localization.AtPrime p)
      (LocalizedModule.mkLinearMap p.primeCompl M)
  let b := Module.Free.chooseBasis (Localization.AtPrime p) (LocalizedModule p.primeCompl M)
  obtain ⟨r, hr, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) (Localization.AtPrime p) b
  refine ⟨r, Fintype.card (Module.Free.ChooseBasisIndex (Localization.AtPrime p)
    (LocalizedModule p.primeCompl M)), fun h0 ↦ hr (h0 ▸ p.zero_mem),
    ⟨b'.reindex (Fintype.equivFin _)⟩⟩

end Algebra

section Chart

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For a morphism `V ⟶ U` of affine charts and a module that is cartesian on affine charts, the
sections over `V` are the base change of those over `U`. -/
theorem isBaseChange_chartRestrictLinear {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hF : IsAlgebraicSpace B S hS F} (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {U V : SmallEtale B S hS F}
    (hU : IsAffine (chartScheme U)) (hV : IsAffine (chartScheme V)) (f : V ⟶ U) :
    letI := chartAlgebra (hF := hF) f
    letI := chartSectionsModule G f
    haveI := chartSections_isScalarTower G f
    IsBaseChange (chartRing B S hS F hF V) (chartRestrictLinear G f) := by
  let := chartAlgebra (hF := hF) f
  let := chartSectionsModule G f
  have := chartSections_isScalarTower G f
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective (sectionsBaseChange G f) (hG U V hU hV f))
    fun x ↦ sectionsBaseChange_one_tmul G f x

/-- For a morphism `V ⟶ U` of affine charts and a module that is cartesian on affine charts, a basis
of the sections over `U` restricts to a basis of the sections over `V`. -/
theorem exists_basis_restrict {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hF : IsAlgebraicSpace B S hS F} (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {U V : SmallEtale B S hS F}
    (hU : IsAffine (chartScheme U)) (hV : IsAffine (chartScheme V)) (f : V ⟶ U) {ι : Type*}
    (b : Module.Basis ι (chartRing B S hS F hF U) (G.val.obj (op U))) :
    ∃ b' : Module.Basis ι (chartRing B S hS F hF V) (G.val.obj (op V)),
      ∀ i, b' i = G.val.map f.op (b i) := by
  let := chartAlgebra (hF := hF) f
  let := chartSectionsModule G f
  have := chartSections_isScalarTower G f
  have h := isBaseChange_chartRestrictLinear G hG hU hV f
  exact ⟨h.basis b, h.basis_apply b⟩

variable (B S hS) (X : AlgebraicSpaces B S hS)

/-- A nonempty Noetherian algebraic space has a nonempty affine open subscheme. -/
theorem exists_isOpenImmersion_isAffine_chart
    (hN : IsNoetherian B S hS X.1) (x : points B S hS X.1) :
    ∃ C : SmallEtale B S hS X.1, IsOpenImmersion B S hS C.1.hom ∧
      IsAffine (chartScheme C) ∧ Nonempty (chartScheme C) := by
  have hqs := isZariskiLocallyQuasiSeparatedOver_of_quasiSeparated B S hS X.1 X.2 hN.2.1
  have hdec := isDecentSpace_of_isZariskiLocallyQuasiSeparatedOver B S hS X.1 X.2 hqs
  obtain ⟨H, hHopen, hHrep, hHdense⟩ :=
    exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace B S hS X.2 hdec
  obtain ⟨w⟩ : Nonempty (points B S hS H.toFunctor) := hHdense.nonempty_iff.mpr ⟨x⟩
  let e := H.toFunctor.reprW
  let q : yoneda.obj H.toFunctor.reprX ⟶ X.1 := e.hom ≫ H.ι
  have hq : IsOpenImmersion B S hS q :=
    MorphismProperty.RespectsIso.precomp _ e.hom H.ι hHopen.2
  let C₀ : SmallEtale B S hS X.1 :=
    ⟨CostructuredArrow.mk q, presheaf_etale_of_isOpenImmersion B S hS hq⟩
  let y : chartScheme C₀ :=
    pointsToScheme B S hS H.toFunctor.reprX (pointsMap B S hS H.toFunctor e.inv w)
  obtain ⟨O, hO, hyO, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨openChart B S hS X.1 C₀ O, isOpenImmersion_openChart C₀ hq O, hO, ⟨⟨y, hyO⟩⟩⟩

/-- Let `G` be a coherent module on a nonempty reduced Noetherian algebraic space. Then there is a
nonempty affine open subscheme over which the sections of `G` are a free module of finite rank. -/
theorem exists_isOpenImmersion_isAffine_chart_basis
    (hN : IsNoetherian B S hS X.1)
    (hred : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsReduced Y))
    (x : points B S hS X.1) (G : Modules.{u, u} B S hS X.1 X.2)
    (hG : IsCoherent B S hS X.1 X.2 G) :
    ∃ C : SmallEtale B S hS X.1, IsOpenImmersion B S hS C.1.hom ∧
      IsAffine (chartScheme C) ∧ Nonempty (chartScheme C) ∧
      ∃ n : ℕ, Nonempty (Module.Basis (Fin n) (chartRing B S hS X.1 X.2 C) (G.val.obj (op C))) := by
  obtain ⟨C₀, hC₀, hC₀aff, ⟨c⟩⟩ := exists_isOpenImmersion_isAffine_chart B S hS X hN x
  have hGcart : IsCartesianOnAffineCharts G :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 G hG.toIsQuasicoherentOnSite
  have _ : IsReduced (chartScheme C₀) := isReduced_chartScheme B S hS X hred C₀
  have _ : IsLocallyNoetherian (chartScheme C₀) :=
    isLocallyNoetherian_chartScheme B S hS X hN.2.2 C₀
  have hnt : Nontrivial (chartRing B S hS X.1 X.2 C₀) :=
    ⟨⟨1, 0, one_ne_zero_structureRingSheaf_obj B S hS C₀ c⟩⟩
  have hredR : _root_.IsReduced (chartRing B S hS X.1 X.2 C₀) :=
    inferInstanceAs (_root_.IsReduced Γ(chartScheme C₀, ⊤))
  have hnoeth : IsNoetherianRing (chartRing B S hS X.1 X.2 C₀) :=
    IsLocallyNoetherian.component_noetherian (X := chartScheme C₀)
      ⟨⊤, isAffineOpen_top (chartScheme C₀)⟩
  have hfin : Module.Finite (chartRing B S hS X.1 X.2 C₀) (G.val.obj (op C₀)) :=
    moduleFinite_sections_of_isCoherent B S hS X.1 X.2 G hG hC₀aff
  obtain ⟨r, n, hr, ⟨b⟩⟩ :=
    exists_ne_zero_basis_localizedModule_away (chartRing B S hS X.1 X.2 C₀) (G.val.obj (op C₀))
  set O : (chartScheme C₀).Opens := (chartScheme C₀).basicOpen r
  let ι := openChartInclusion B S hS X.1 C₀ O
  let := chartAlgebra (hF := X.2) ι
  let := chartSectionsModule G ι
  have := chartSections_isScalarTower G ι
  have := isLocalization_away_chartRing_openChart_basicOpen B S hS X.2 C₀ hC₀aff r
  have := isLocalizedModule_chartRestrictLinear_openChart_basicOpen B S hS X.2 G hGcart
    C₀ hC₀aff r
  obtain ⟨b'⟩ := nonempty_basis_of_isLocalizedModule_away
    (R' := chartRing B S hS X.1 X.2 (openChart B S hS X.1 C₀ O)) r (chartRestrictLinear G ι) b
  obtain ⟨y, hy⟩ := nonempty_basicOpen_of_ne_zero (chartScheme C₀) (r := r) hr
  exact ⟨_, isOpenImmersion_openChart C₀ hC₀ O,
    isAffine_chartScheme_openChart_basicOpen B S hS X.1 C₀ hC₀aff r, ⟨⟨y, hy⟩⟩, n, ⟨b'⟩⟩

end Chart

end AlgebraicGeometry.Space
