/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperRepresentableDirectImageCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimits
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.Topology.Dimension.NowhereDense
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.IdealTimesModule
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# Direct images of coherent modules along proper representable morphisms

Let `f : X ⟶ Y` be a proper representable morphism of algebraic spaces with `Y` locally Noetherian,
and `𝓕` a coherent `𝒪_X`-module.  Then `f_*𝓕` is coherent: over an affine étale chart of `Y` its
sections are the global sections of a coherent module on a proper scheme.

## Main results

* `moduleFinite_restrictScalars_appTop_sectionsTop`: global sections of a coherent module on a
  scheme that is proper over an affine Noetherian scheme are finite.
* `moduleFinite_modulePushforward_val_obj_of_isProper`: the sections of `f_*𝓕` over an affine chart
  are finite.
* `isCoherent_modulePushforward_of_isProper`: `f_*𝓕` is coherent.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02O6, 03M9, 071Z, 07UB, 07UH
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### Global sections over a proper scheme -/

/-- Finiteness of a module over a second ring, by restriction of scalars, is invariant under
isomorphism. -/
private theorem moduleFinite_restrictScalars_of_iso {R R' : Type*} [Ring R] [CommRing R']
    (φ : R' →+* R) {M N : ModuleCat.{u} R} (e : M ≅ N)
    [Module.Finite R' ((ModuleCat.restrictScalars φ).obj M)] :
    Module.Finite R' ((ModuleCat.restrictScalars φ).obj N) :=
  Module.Finite.equiv ((ModuleCat.restrictScalars φ).mapIso e).toLinearEquiv

/-- The global sections of a coherent module on a scheme that is proper over an affine locally
Noetherian scheme are a finite module over the functions on the base: [Stacks, Tag 02O6] in degree
zero. -/
theorem moduleFinite_restrictScalars_appTop_sectionsTop {T A : Scheme.{u}} (g : T ⟶ A)
    [_root_.AlgebraicGeometry.IsProper g] [IsAffine A] [IsLocallyNoetherian A] (N : T.Modules)
    [N.IsCoherent] :
    Module.Finite Γ(A, ⊤) ((ModuleCat.restrictScalars g.appTop.hom).obj (N.val.obj (op ⊤))) := by
  have := ProperCoherenceWitness.moduleFinite_cohomology g N 0
  exact moduleFinite_restrictScalars_of_iso g.appTop.hom
    ((moduleGlobalSections T).rightDerivedZeroIsoSelf.app N)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### Sections over an affine chart of the target -/

/-- The base change of a proper representable morphism to an étale chart is a proper morphism of
schemes. -/
theorem isProper_toScheme_smallBaseChangeProjection (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (hfp : IsProper B S hS f.hom)
    (A : SmallEtale B S hS Y.1) :
    _root_.AlgebraicGeometry.IsProper
      ((BigFppfOver.toScheme B S hS).map ((smallBaseChangeProjection B S hS f hf).app A)) :=
  ((presheaf_isProper_iff B S hS f.hom X.2 Y.2 hf).1 hfp).property _ _ _ (hf.isPullback A.1.hom)

/-- Let the scheme of the chart `T` of a locally Noetherian algebraic space be proper over an affine
locally Noetherian scheme `A`.  Then the sections over `T` of a coherent module are a finite module
over the functions on `A`. -/
private theorem moduleFinite_chartRestrictionSheaf_of_isProper
    (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : IsCoherent B S hS X.1 X.2 M)
    (T : SmallEtale B S hS X.1) {A : Scheme.{u}} [IsAffine A] [IsLocallyNoetherian A]
    (g : chartScheme T ⟶ A) [_root_.AlgebraicGeometry.IsProper g] :
    Module.Finite Γ(A, ⊤) ((ModuleCat.restrictScalars g.appTop.hom).obj
      ((chartRestrictionSheaf B S hS X M T).val.obj (op ⊤))) := by
  have : (chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite T).IsCoherent :=
    isCoherent_chartSchemeModule_of_isLocallyNoetherian B S hS X M hM T
      (isLocallyNoetherian_chart B S hS hX T)
  have h₀ : Module.Finite Γ(A, ⊤) ((ModuleCat.restrictScalars g.appTop.hom).obj
      ((SheafOfModules.evaluation _ (op ⊤)).obj
        (chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite T))) :=
    moduleFinite_restrictScalars_appTop_sectionsTop g _
  exact moduleFinite_restrictScalars_of_iso g.appTop.hom
    ((SheafOfModules.evaluation _ (op ⊤)).mapIso
      ((restrictToChartIsoChartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite T).symm ≪≫
        restrictToChartIsoChartRestrictionSheaf B S hS X M T))

/-- Let `f : X ⟶ Y` be proper and representable with `Y` locally Noetherian, and `𝓕` coherent.  The
sections of `f_*𝓕` over an affine étale chart of `Y` are a finite module over the functions on the
chart. -/
theorem moduleFinite_modulePushforward_val_obj_of_isProper (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (hfp : IsProper B S hS f.hom)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : IsCoherent B S hS X.1 X.2 M)
    (A : SmallEtale B S hS Y.1) (hA : IsAffine (chartScheme A)) :
    Module.Finite (chartRing B S hS Y.1 Y.2 A)
      (((modulePushforward B S hS f).obj M).val.obj (op A)) := by
  refine DCAG.SheafOfModules.moduleFinite_sections_of_iso
    ((modulePushforwardChartIso B S hS f hf).app M) A ?_
  let T' := (smallBaseChange B S hS f hf).obj A
  let g₀ := (BigFppfOver.toScheme B S hS).map ((smallBaseChangeProjection B S hS f hf).app A)
  have : _root_.AlgebraicGeometry.IsProper g₀ :=
    isProper_toScheme_smallBaseChangeProjection B S hS f hf hfp A
  have : IsLocallyNoetherian (chartScheme A) := isLocallyNoetherian_chart B S hS hY A
  have h₁ := moduleFinite_chartRestrictionSheaf_of_isProper B S hS
    (isLocallyNoetherian_of_isLocallyOfFiniteType B S hS X.2 Y.2 f.hom hfp.2.1.1 hY) M hM T' g₀
  let R₂ := (smallEtaleRingSheaf B S hS Y.1 Y.2).obj.obj (op A)
  let Yt := (ModuleCat.restrictScalars g₀.appTop.hom).obj
    ((chartRestrictionSheaf B S hS X M T').val.obj (op ⊤))
  let : Module R₂ Yt := (inferInstance : Module Γ(chartScheme A, ⊤) Yt)
  have h₂ : Module.Finite R₂ Yt := h₁
  let ι := M.val.presheaf.mapIso (@asIso _ _ _ _ (chartOpensTopHom B S hS X T')
    (isIso_chartOpensTopHom B S hS X T')).op
  let φ : ((smallBaseChangeModulePushforward B S hS f hf).obj M).val.obj (op A) →ₗ[R₂] Yt :=
    { toFun := fun x ↦ ULift.up (M.val.map (chartOpensTopHom B S hS X T').op x)
      map_add' := fun x y ↦ congrArg ULift.up (map_add _ x y)
      map_smul' := fun a x ↦ congrArg ULift.up (PresheafOfModules.map_smul _ _ _ _) }
  exact (Module.Finite.equiv (LinearEquiv.ofBijective φ
    (Equiv.ulift.symm.bijective.comp ι.addCommGroupIsoToAddEquiv.bijective)).symm :
    Module.Finite R₂ (((smallBaseChangeModulePushforward B S hS f hf).obj M).val.obj (op A)))

/-! ### Coherence of the direct image -/

/-- Let `f : X ⟶ Y` be proper and representable with `Y` locally Noetherian, and `𝓕` coherent.  Then
`f_*𝓕` is coherent. -/
theorem isCoherent_modulePushforward_of_isProper (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (hfp : IsProper B S hS f.hom)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : IsCoherent B S hS X.1 X.2 M) :
    IsCoherent B S hS Y.1 Y.2 ((modulePushforward B S hS f).obj M) :=
  have : M.IsQuasicoherentOnSite := hM.toIsQuasicoherentOnSite
  isCoherent_of_isQuasicoherentOnSite_of_forall_affine_moduleFinite B S hS Y.1 Y.2 hY _
    (isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS f hfp.2.1.2
      (isQuasiSeparated_of_isSeparated B S hS hfp.1) M this)
    (fun A hA ↦ moduleFinite_modulePushforward_val_obj_of_isProper B S hS f hf hfp hY M hM A hA)

end AlgebraicGeometry.Space

end
