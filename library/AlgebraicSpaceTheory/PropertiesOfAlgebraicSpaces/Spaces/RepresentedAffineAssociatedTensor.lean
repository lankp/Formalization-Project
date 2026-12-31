/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffineAssociatedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperHigherDirectImageCoherent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfect
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DefiningIdealSheafKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupportEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartPointLifts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PerfectnessLocalOnSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleIsoEquivalence
public import Preliminaries.Categories.Monoidal.RigidLift
public import Preliminaries.CohomologyOfSheaves.CechSpectralSequence.SequenceAndSecondPage
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackLocality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictFunctorInjectives
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.TwoOpens
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedBoundedAboveLocal
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomothetyOfUnitHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualAtTheSpaceHypothesis
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.PowerTorsionRestriction
public import Preliminaries.CohomologyOfSheaves.Noetherian.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.DerivedTensorDatumBridge
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RetractOfAPerfectObject
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.RingedSiteComparison
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatSurjectiveDescent
public import Preliminaries.CohomologyOfSheaves.TransportAlongAnIsomorphism
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.RelativeCupProduct
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryBounds
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOverAnObjectNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedBiduality
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsOfASpace
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedRestrictionMonoidal
public import Preliminaries.CohomologyOnSites.Perfect.DistinguishedTrianglesGeneral
public import Preliminaries.CohomologyOnSites.Perfect.PseudoCoherenceGeneral
public import Preliminaries.CohomologyOnSites.Perfect.SiteEquivalenceTransport
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CoherentModules
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CohomologyBoundedAbove
public import Preliminaries.ModulesOnSites.Sheaf.ZeroLocality
public import Preliminaries.CommutativeAlgebra.Ext.DerivedFiniteness
public import Preliminaries.CommutativeAlgebra.Flat.Lazard
public import Preliminaries.DerivedCategories.ConeOfScalar
public import Preliminaries.DerivedCategories.ConeOfZero
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowCoreflection
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction
public import Preliminaries.DerivedCategories.HomBicomplexExt
public import Preliminaries.DerivedCategories.Koszul.AlternatingCechFunctor
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackCoherence
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorUnitIsoLeftNaturality
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.ModulesOnSites.Sheaf.TensorGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.TensorQuasicoherentOnSite
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedRestriction
public import Preliminaries.ModulesOnSites.Sheaf.TerminalObjectFreeResolution
public import Preliminaries.ModulesOnSites.Spaces.Perfect.SheafTensorUnitIsoLeftMaps
public import Preliminaries.ModulesOnSites.Spaces.QuasicoherentDerivedTensor
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposId
public import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleProjectiveDetection
public import Preliminaries.MoreOnAlgebra.DerivedCategory.KInjectiveProducts
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonExactFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatExactPairing
public import Preliminaries.MoreOnAlgebra.DerivedCategory.PerfectApproximation
public import Preliminaries.MoreOnAlgebra.Homology.Koszul.ContragredientComplex
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransportEquivalence
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.ColimitHom
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.Cech.AlternatingAffineIntersections
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
public import SchemeTheory.CohomologyOfSchemes.QcohShortExact.MayerVietorisInjective
public import SchemeTheory.ConstructionsOfSchemes.EilenbergWatts.DevissageNatTrans
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFinitePresentation
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleSliceFiniteType
public import SchemeTheory.EtaleCohomology.WeightedTrace.WeightedTraceDerived
public import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification
public import SchemeTheory.Schemes.Cohomology.Cech.StandardCoverCofinality
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion

/-!
# Tensor products of quasi-coherent modules on an affine scheme

Let $U = \operatorname{Spec} R$. For $R$-modules $M$ and $N$ with associated modules $\widetilde M$
and $\widetilde N$ on the small étale site of $h_U$, $(M \otimes_R N)^\sim \cong \widetilde M
\otimes \widetilde N$. If $M$ is flat, so is $\widetilde M$.

## Main definitions

* `AlgebraicGeometry.Space.representedAffineTensorSectionsNatTrans`: the natural map $M \otimes_R N
  \to \Gamma(\widetilde M \otimes \widetilde N)$.
* `AlgebraicGeometry.Space.representedAffineAssociatedTensorIso`: the isomorphism $(M \otimes_R
  N)^\sim \cong \widetilde M \otimes \widetilde N$.

## Main results

* `AlgebraicGeometry.Space.isFlat_representedAffineAssociated_obj`: $\widetilde M$ is flat for $M$
  flat.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- The tensor product of modules on the small étale site of $h_U$. -/
abbrev representedAffineTensor :
    Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) ⥤
      Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) ⥤
        Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) :=
  DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u}
    (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O

/-- The associated module of $R$ is the structure sheaf. -/
abbrev representedAffineAssociatedUnitIso :
    (representedAffineAssociated B S hS U).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O) :=
  representedAffineAssociatedObjUnitIso B S hS U

/-- The isomorphism $\mathcal O \otimes M \cong M$ on the small étale site of $h_U$. -/
abbrev representedAffineLeftUnitor
    (M : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) :
    ((representedAffineTensor B S hS U).obj
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O))).obj
        M ≅ M :=
  DCAG.SheafOfModules.Tensor.sheafTensorUnitIsoLeft _ M

instance : (representedAffineAssociated B S hS U).Full :=
  (representedAffineAssociatedFullyFaithful B S hS U).full

instance : (representedAffineAssociated B S hS U).Faithful :=
  (representedAffineAssociatedFullyFaithful B S hS U).faithful

/-- For a quasi-coherent module $M$ on $h_U$, $\Gamma(M)^\sim \cong M$. -/
theorem isIso_representedAffineAssociatedAdjunction_counit_app_tensor
    (M : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hM : M.IsQuasicoherentOnSite) :
    IsIso ((representedAffineAssociatedAdjunction B S hS U).counit.app M) :=
  (representedAffineAssociatedAdjunction B S hS U).isIso_counit_app_of_iso
    ((ObjectProperty.ι _).mapIso
        ((representedAffineAssoc B S hS U).counitIso.app ⟨M, hM⟩).symm ≪≫
      (representedAffineAssociatedIso B S hS U).app
        ((representedAffineAssoc B S hS U).inverse.obj ⟨M, hM⟩))

/-- The isomorphism $\widetilde R \otimes M \cong M$ for a module $M$ on $h_U$. -/
def representedAffineUnitTensorIso
    (M : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) :
    ((representedAffineTensor B S hS U).obj ((representedAffineAssociated B S hS U).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))).obj M ≅ M :=
  ((representedAffineTensor B S hS U).mapIso (representedAffineAssociatedUnitIso B S hS U)).app M ≪≫
    representedAffineLeftUnitor B S hS U M

/-- The isomorphism $\widetilde R \otimes M \cong M$ is natural in $M$. -/
@[reassoc]
theorem representedAffineUnitTensorIso_naturality
    {M M' : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)}
    (f : M ⟶ M') :
    ((representedAffineTensor B S hS U).obj ((representedAffineAssociated B S hS U).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))).map f ≫
        (representedAffineUnitTensorIso B S hS U M').hom =
      (representedAffineUnitTensorIso B S hS U M).hom ≫ f := by
  simp only [representedAffineUnitTensorIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [← Category.assoc, NatTrans.naturality, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·)
    (DCAG.SheafOfModules.Tensor.sheafTensorUnitIsoLeft_naturality _ f)

/-- The natural transformation $\widetilde R \otimes \widetilde N \to \widetilde N$ of functors in
the $R$-module $N$. -/
def representedAffineUnitTensorNatTrans :
    representedAffineAssociated B S hS U ⋙ (representedAffineTensor B S hS U).obj
        ((representedAffineAssociated B S hS U).obj
          (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
            Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) ⟶
      representedAffineAssociated B S hS U where
  app N := (representedAffineUnitTensorIso B S hS U _).hom
  naturality _ _ f := by
    rw [Functor.comp_map]
    exact representedAffineUnitTensorIso_naturality B S hS U _

/-- The multiplication by $r \in R$ on the associated modules, as a natural transformation. -/
def representedAffineAssociatedSmul (r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    representedAffineAssociated B S hS U ⟶ representedAffineAssociated B S hS U where
  app N := (representedAffineAssociated B S hS U).map (r • 𝟙 N)
  naturality _ _ f := by
    simp only [← Functor.map_comp, Linear.comp_smul, Linear.smul_comp, Category.id_comp,
      Category.comp_id]

/-- The multiplication by $r \in R$ on $\widetilde R$ induces on $\widetilde R \otimes \widetilde N
\cong \widetilde N$ the multiplication by $r$. -/
theorem representedAffine_map_smul_tensor (r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    (N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    ((representedAffineTensor B S hS U).map ((representedAffineAssociated B S hS U).map
        (r • 𝟙 (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))))).app
        ((representedAffineAssociated B S hS U).obj N) ≫
      (representedAffineUnitTensorIso B S hS U _).hom =
    (representedAffineUnitTensorIso B S hS U _).hom ≫
      (representedAffineAssociated B S hS U).map (r • 𝟙 N) := by
  have := (representedAffineAssociatedAdjunction B S hS U).leftAdjoint_preservesColimits
  have := DCAG.SheafOfModules.preservesColimits_sheafTensorObj
    (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O
    ((representedAffineAssociated B S hS U).obj
      (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))
  suffices h : Functor.whiskerLeft (representedAffineAssociated B S hS U)
      ((representedAffineTensor B S hS U).map ((representedAffineAssociated B S hS U).map
        (r • 𝟙 (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))))) ≫
        representedAffineUnitTensorNatTrans B S hS U =
      representedAffineUnitTensorNatTrans B S hS U ≫ representedAffineAssociatedSmul B S hS U r from
    congrArg (fun φ ↦ φ.app N) h
  refine DCAG.EilenbergWatts.natTrans_ext_of_app_unit ?_
  change ((representedAffineTensor B S hS U).map ((representedAffineAssociated B S hS U).map
        (r • 𝟙 _))).app _ ≫ (representedAffineUnitTensorIso B S hS U _).hom =
    (representedAffineUnitTensorIso B S hS U _).hom ≫
      (representedAffineAssociated B S hS U).map (r • 𝟙 _)
  exact DCAG.SheafOfModules.Tensor.sheafTensorMap_app_comp_sheafTensorUnitIsoLeft_of_iso _
    (representedAffineAssociatedUnitIso B S hS U) _

variable (N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))

/-- The functor $M \mapsto \Gamma(\widetilde M \otimes \widetilde N)$ on $R$-modules. -/
abbrev representedAffineTensorSections :
    ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) ⥤
      ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
  representedAffineAssociated B S hS U ⋙
    (representedAffineTensor B S hS U).flip.obj ((representedAffineAssociated B S hS U).obj N) ⋙
      representedAffineSections B S hS U

/-- The multiplication by $r$ on $R$ induces the multiplication by $r$ on $\Gamma(\widetilde R
\otimes \widetilde N)$. -/
theorem representedAffineTensorSections_map_smul (r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (representedAffineTensorSections B S hS U N).map
        (r • 𝟙 (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) =
      r • 𝟙 ((representedAffineTensorSections B S hS U N).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) := by
  have hb := congrArg (representedAffineSections B S hS U).map
    (representedAffine_map_smul_tensor B S hS U r N)
  rw [Functor.map_comp, Functor.map_comp] at hb
  have hη : (representedAffineSections B S hS U).map
      ((representedAffineAssociated B S hS U).map (r • 𝟙 N)) =
        r • 𝟙 ((representedAffineSections B S hS U).obj
          ((representedAffineAssociated B S hS U).obj N)) := by
    have h := (representedAffineAssociatedAdjunction B S hS U).unit.naturality (r • 𝟙 N)
    rw [← Iso.cancel_iso_hom_left
      (asIso ((representedAffineAssociatedAdjunction B S hS U).unit.app N)), asIso_hom]
    refine (h.symm.trans ?_)
    rw [Functor.id_map]
    ext x
    simp
  rw [hη] at hb
  rw [← Iso.cancel_iso_hom_right _ _ ((representedAffineSections B S hS U).mapIso
    (representedAffineUnitTensorIso B S hS U _)), Functor.mapIso_hom]
  refine hb.trans ?_
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The isomorphism $N \cong \Gamma(\widetilde R \otimes \widetilde N)$. -/
def representedAffineTensorSectionsUnitIso :
    N ≅ (representedAffineTensorSections B S hS U N).obj
      (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :=
  asIso ((representedAffineAssociatedAdjunction B S hS U).unit.app N) ≪≫
    (representedAffineSections B S hS U).mapIso (representedAffineUnitTensorIso B S hS U _).symm

/-- The functor $M \mapsto M \otimes X$ on the modules on $h_U$ is additive. -/
instance additive_representedAffineTensor_flip_obj
    (X : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) :
    ((representedAffineTensor B S hS U).flip.obj X).Additive where
  map_add {_ _ f g} := by
    simp only [Functor.flip_obj_map, Functor.map_add, NatTrans.app_add]

/-- The bilinear map $M \times N \to \Gamma(\widetilde M \otimes \widetilde N)$ which sends $(a, n)$
to the image of $n \in \Gamma(\widetilde R \otimes \widetilde N)$ under the map $R \to M$ with $1
\mapsto a$. -/
def representedAffineTensorSectionsBilin
    (M : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    M →ₗ[Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)] N →ₗ[Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]
      (representedAffineTensorSections B S hS U N).obj M :=
  LinearMap.mk₂ _
    (fun a n ↦ ((representedAffineTensorSections B S hS U N).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton _ M a))).hom
        ((representedAffineTensorSectionsUnitIso B S hS U N).hom.hom n))
    (fun a₁ a₂ n ↦ by
      simp only [LinearMap.toSpanSingleton_add, ModuleCat.ofHom_add, Functor.map_add,
        ModuleCat.hom_add, LinearMap.add_apply])
    (fun r a n ↦ by
      have h : ModuleCat.ofHom (LinearMap.toSpanSingleton _ M (r • a)) =
          (r • 𝟙 (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
            Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) ≫
            ModuleCat.ofHom (LinearMap.toSpanSingleton _ M a) := by
        ext
        simp [smul_smul]
      rw [h, Functor.map_comp, representedAffineTensorSections_map_smul]
      simp only [Linear.smul_comp, Category.id_comp]
      rfl)
    (fun a n₁ n₂ ↦ by simp only [map_add])
    (fun r a n ↦ by simp only [map_smul])

/-- The map $M \otimes_R N \to \Gamma(\widetilde M \otimes \widetilde N)$. -/
def representedAffineTensorSectionsMap
    (M : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    M ⊗ N ⟶ (representedAffineTensorSections B S hS U N).obj M :=
  ModuleCat.ofHom (X := TensorProduct Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) M N)
    (Y := (representedAffineTensorSections B S hS U N).obj M)
    (TensorProduct.lift (representedAffineTensorSectionsBilin B S hS U N M))

/-- The image of $a \otimes n$ in $\Gamma(\widetilde M \otimes \widetilde N)$ is that of $n \in
\Gamma(\widetilde R \otimes \widetilde N)$ under the map $R \to M$ with $1 \mapsto a$. -/
theorem representedAffineTensorSectionsMap_tmul
    (M : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) (a : M) (n : N) :
    (representedAffineTensorSectionsMap B S hS U N M).hom (a ⊗ₜ n) =
      ((representedAffineTensorSections B S hS U N).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton _ M a))).hom
          ((representedAffineTensorSectionsUnitIso B S hS U N).hom.hom n) := rfl

/-- The map $M \otimes_R N \to \Gamma(\widetilde M \otimes \widetilde N)$ is natural in $M$. -/
theorem representedAffineTensorSectionsMap_naturality
    {M M' : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)} (f : M ⟶ M') :
    f ▷ N ≫ representedAffineTensorSectionsMap B S hS U N M' =
      representedAffineTensorSectionsMap B S hS U N M ≫
        (representedAffineTensorSections B S hS U N).map f := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a n ↦ ?_
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton _ M a) ≫ f =
      ModuleCat.ofHom (LinearMap.toSpanSingleton _ M' (f.hom a)) := by
    ext
    simp
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, representedAffineTensorSectionsMap_tmul,
    representedAffineTensorSectionsMap_tmul, ← h, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- The natural transformation $M \otimes_R N \to \Gamma(\widetilde M \otimes \widetilde N)$ of
functors in $M$. -/
def representedAffineTensorSectionsNatTrans :
    tensorRight N ⟶ representedAffineTensorSections B S hS U N where
  app M := representedAffineTensorSectionsMap B S hS U N M
  naturality _ _ f := representedAffineTensorSectionsMap_naturality B S hS U N f

/-- For $M = R$ the map $R \otimes_R N \to \Gamma(\widetilde R \otimes \widetilde N)$ is the
isomorphism $R \otimes_R N \cong N \cong \Gamma(\widetilde R \otimes \widetilde N)$. -/
theorem representedAffineTensorSectionsNatTrans_app_unit :
    (representedAffineTensorSectionsNatTrans B S hS U N).app
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) =
      (λ_ N).hom ≫ (representedAffineTensorSectionsUnitIso B S hS U N).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a n ↦ ?_
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton _ (ModuleCat.of Γ((BigFppfOver.toScheme
      B S hS).obj U, ⊤) Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) a) =
      a • 𝟙 (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) := by
    ext
    simp [mul_comm]
  change (representedAffineTensorSectionsMap B S hS U N _).hom (a ⊗ₜ n) = _
  rw [representedAffineTensorSectionsMap_tmul, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, h, representedAffineTensorSections_map_smul,
    map_smul]
  rfl

/-- The map $R \otimes_R N \to \Gamma(\widetilde R \otimes \widetilde N)$ is an isomorphism. -/
instance isIso_representedAffineTensorSectionsNatTrans_app_unit :
    IsIso ((representedAffineTensorSectionsNatTrans B S hS U N).app
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) := by
  rw [representedAffineTensorSectionsNatTrans_app_unit]
  infer_instance

/-- The natural map $(M \otimes_R N)^\sim \to \widetilde M \otimes \widetilde N$. -/
def representedAffineAssociatedTensorHom :
    tensorRight N ⋙ representedAffineAssociated B S hS U ⟶
      representedAffineAssociated B S hS U ⋙
        (representedAffineTensor B S hS U).flip.obj
          ((representedAffineAssociated B S hS U).obj N) where
  app M := (representedAffineAssociated B S hS U).map
      ((representedAffineTensorSectionsNatTrans B S hS U N).app M) ≫
    (representedAffineAssociatedAdjunction B S hS U).counit.app _
  naturality M M' f := by
    have h1 := congrArg (representedAffineAssociated B S hS U).map
      ((representedAffineTensorSectionsNatTrans B S hS U N).naturality f)
    have h2 := (representedAffineAssociatedAdjunction B S hS U).counit.naturality
      (((representedAffineTensor B S hS U).flip.obj
        ((representedAffineAssociated B S hS U).obj N)).map
          ((representedAffineAssociated B S hS U).map f))
    rw [Functor.map_comp, Functor.map_comp] at h1
    rw [Functor.comp_map, ← Category.assoc, h1, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) h2

/-- The module $\widetilde M \otimes \widetilde N$ is quasi-coherent. -/
theorem isQuasicoherentOnSite_representedAffineTensor_obj
    (M : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (((representedAffineTensor B S hS U).obj ((representedAffineAssociated B S hS U).obj M)).obj
      ((representedAffineAssociated B S hS U).obj N)).IsQuasicoherentOnSite :=
  DCAG.SheafOfModules.DerivedTensorProduct.isQuasicoherentOnSite_sheafTensor
    (X := smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) _ _
    (isQuasicoherentOnSite_representedAffineAssociated_obj B S hS U M)
    (isQuasicoherentOnSite_representedAffineAssociated_obj B S hS U N)

/-- The map $(M \otimes_R N)^\sim \to \widetilde M \otimes \widetilde N$ is an isomorphism. -/
instance isIso_representedAffineAssociatedTensorHom :
    IsIso (representedAffineAssociatedTensorHom B S hS U N) := by
  have := (representedAffineAssociatedAdjunction B S hS U).leftAdjoint_preservesColimits
  have := DCAG.SheafOfModules.preservesColimits_sheafTensorFlipObj
    (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O
    ((representedAffineAssociated B S hS U).obj N)
  have : PreservesColimitsOfSize.{u, u}
      (tensorRight N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) ⥤ _) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N)
  have : IsIso ((representedAffineAssociatedTensorHom B S hS U N).app
      (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) := by
    have hc := isIso_representedAffineAssociatedAdjunction_counit_app_tensor B S hS U _
      (isQuasicoherentOnSite_representedAffineTensor_obj B S hS U N
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hc
  have : ∀ M, IsIso ((representedAffineAssociatedTensorHom B S hS U N).app M) :=
    DCAG.EilenbergWatts.isIso_app_of_isIso_app_unit _
  exact NatIso.isIso_of_isIso_app _

/-- The isomorphism $(M \otimes_R N)^\sim \cong \widetilde M \otimes \widetilde N$, natural in $M$.
-/
def representedAffineAssociatedTensorIso :
    tensorRight N ⋙ representedAffineAssociated B S hS U ≅
      representedAffineAssociated B S hS U ⋙
        (representedAffineTensor B S hS U).flip.obj
          ((representedAffineAssociated B S hS U).obj N) :=
  asIso (representedAffineAssociatedTensorHom B S hS U N)

/-! ### Flatness -/

section Flat

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

omit N in
/-- The associated module of a projective $R$-module is flat. -/
theorem isFlat_representedAffineAssociated_obj_of_projective
    (P : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) [Projective P] :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O)
      ((representedAffineAssociated B S hS U).obj P) := by
  have := (representedAffineAssociatedAdjunction B S hS U).leftAdjoint_preservesColimits
  set X := smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
  have hsum : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u} (O := X.O)
      ((representedAffineAssociated B S hS U).obj
        (∐ fun _ : P ↦ ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) := by
    refine DCAG.SheafOfModules.FlatRetract.isFlat_of_iso X.O
      (PreservesCoproduct.iso (representedAffineAssociated B S hS U) _).symm ?_
    refine DCAG.SheafOfModules.FlatColimits.isFlat_coproduct (J := X.J) (O := X.O) _ fun _ ↦ ?_
    exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso X.O
      (representedAffineAssociatedUnitIso B S hS U).symm
      (DCAG.SheafOfModules.isFlat_unit X.O)
  refine DCAG.SheafOfModules.FlatRetract.isFlat_of_retract X.O
    ((representedAffineAssociated B S hS U).map
      (Projective.factorThru (𝟙 P) (DCAG.EilenbergWatts.freeCover P)))
    ((representedAffineAssociated B S hS U).map (DCAG.EilenbergWatts.freeCover P)) ?_ hsum
  rw [← Functor.map_comp, Projective.factorThru_comp, CategoryTheory.Functor.map_id]

omit N in
/-- The associated module of a flat $R$-module is flat. -/
theorem isFlat_representedAffineAssociated_obj
    (M : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    [Module.Flat Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) M] :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O)
      ((representedAffineAssociated B S hS U).obj M) := by
  have := (representedAffineAssociatedAdjunction B S hS U).leftAdjoint_preservesColimits
  set X := smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
  obtain ⟨ι, _, _, _, _, G, _, _, f, _, hfree, -, ⟨e⟩⟩ :=
    flat_exists_directLimit_free_finite (R := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) M
  have hc := isColimitOfPreserves (representedAffineAssociated B S hS U)
    (ModuleCat.directLimitIsColimit G f)
  have hG : ∀ i, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u} (O := X.O)
      (((ModuleCat.directLimitDiagram G f) ⋙ representedAffineAssociated B S hS U).obj i) :=
    fun i ↦
      have : Projective ((ModuleCat.directLimitDiagram G f).obj i) :=
        ModuleCat.projective_of_free
          (M := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) (G i))
          (Module.Free.chooseBasis Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) (G i))
      isFlat_representedAffineAssociated_obj_of_projective B S hS U _
  refine DCAG.SheafOfModules.FlatRetract.isFlat_of_iso X.O
    ((IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc) ≪≫
      (representedAffineAssociated B S hS U).mapIso e.toModuleIso) ?_
  exact DCAG.SheafOfModules.FlatColimits.isFlat_colimit (J := X.J) (O := X.O) _ hG

end Flat

end AlgebraicGeometry.Space
