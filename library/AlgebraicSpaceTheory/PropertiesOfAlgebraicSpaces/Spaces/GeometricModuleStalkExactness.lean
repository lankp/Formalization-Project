/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricModuleStalkExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.GeometricStalkExactness
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.TranscendenceDegreeBound
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatLocusGeometricPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceQuotientQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionAnnihilatedModuleSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.IdealOfClosedSubscheme.Basic
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Varieties.FiberRank.GenericPoint

/-!
# Monomorphisms and epimorphisms of modules on geometric stalks

## Main results

* `AlgebraicGeometry.Space.isZero_iff_subsingleton_geometricModuleStalk`: a module on an algebraic
  space is zero if and only if all its geometric stalks are.
* `AlgebraicGeometry.Space.mono_iff_injective_geometricModuleStalkMap`,
  `AlgebraicGeometry.Space.epi_iff_surjective_geometricModuleStalkMap`: a morphism of modules is a
  monomorphism, or an epimorphism, if and only if it is injective, or surjective, on all geometric
  stalks.

## References

* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)

section Functoriality

variable (x : GeometricPoint B S hS X.1)

/-- The map of geometric stalks of a composite is the composite of the maps. -/
theorem geometricModuleStalkMap_comp {F G H : Modules.{u, m} B S hS X.1 X.2} (φ : F ⟶ G)
    (ψ : G ⟶ H) (z : geometricModuleStalk B S hS X x F) :
    geometricModuleStalkMap B S hS X x (φ ≫ ψ) z =
      geometricModuleStalkMap B S hS X x ψ (geometricModuleStalkMap B S hS X x φ z) := by
  obtain ⟨N, s, rfl⟩ := geometricModuleStalkGerm_jointly_surjective B S hS X x F z
  exact (geometricModuleStalkMap_germ ..).trans
    ((congrArg (geometricModuleStalkMap B S hS X x ψ) (geometricModuleStalkMap_germ ..)).trans
      (geometricModuleStalkMap_germ ..)).symm

/-- The zero morphism is zero on geometric stalks. -/
theorem geometricModuleStalkMap_zero {F G : Modules.{u, m} B S hS X.1 X.2}
    (z : geometricModuleStalk B S hS X x F) :
    geometricModuleStalkMap B S hS X x (0 : F ⟶ G) z = 0 := by
  obtain ⟨N, s, rfl⟩ := geometricModuleStalkGerm_jointly_surjective B S hS X x F z
  have hzero : ((0 : F ⟶ G).val.app (op N.chart)).hom s = 0 := rfl
  rw [geometricModuleStalkMap_germ, hzero, map_zero]

/-- If `φ ≫ ψ = 0`, then the composite of the maps of geometric stalks is zero. -/
private theorem geometricModuleStalkMap_comp_apply_eq_zero {F G H : Modules.{u, m} B S hS X.1 X.2}
    (φ : F ⟶ G) (ψ : G ⟶ H) (h : φ ≫ ψ = 0) (z : geometricModuleStalk B S hS X x F) :
    geometricModuleStalkMap B S hS X x ψ (geometricModuleStalkMap B S hS X x φ z) = 0 := by
  rw [← geometricModuleStalkMap_comp, h, geometricModuleStalkMap_zero]

end Functoriality

/-- An `𝒪_X`-module is zero if and only if all its geometric stalks are zero. -/
theorem isZero_iff_subsingleton_geometricModuleStalk (F : Modules.{u, m} B S hS X.1 X.2) :
    IsZero F ↔
      ∀ x : GeometricPoint B S hS X.1, Subsingleton (geometricModuleStalk B S hS X x F) := by
  rw [← supportOfSheaf_eq_empty_iff_isZero B S hS X F]
  constructor
  · intro h x
    rw [← not_nontrivial_iff_subsingleton]
    intro hnt
    exact Set.eq_empty_iff_forall_notMem.mp h x.image
      ((mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X F x.image).mpr
        ⟨x, rfl, hnt⟩)
  · intro h
    refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
    obtain ⟨ybar, -, hnt⟩ :=
      (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X F y).mp hy
    exact not_subsingleton_iff_nontrivial.mpr hnt (h ybar)

section Stalkwise

attribute [local instance 10000] smallEtaleModulesAbelian

/-- A monomorphism of `𝒪_X`-modules is injective on geometric stalks. -/
theorem injective_geometricModuleStalkMap_of_mono (x : GeometricPoint B S hS X.1)
    {F G : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ G) [Mono φ] :
    Function.Injective (geometricModuleStalkMap B S hS X x φ) := by
  let σ : ShortComplex (Modules.{u, u} B S hS X.1 X.2) :=
    ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  have hσ : σ.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel σ
        (Abelian.monoIsKernelOfCokernel (f := φ) _ (colimit.isColimit _))
      mono_f := inferInstanceAs (Mono φ)
      epi_g := inferInstanceAs (Epi (cokernel.π φ)) }
  exact injective_geometricModuleStalkMap_f_of_shortExact B S hS X x σ hσ

/-- A morphism of `𝒪_X`-modules that is injective on all geometric stalks is a monomorphism. -/
theorem mono_of_injective_geometricModuleStalkMap {F G : Modules.{u, u} B S hS X.1 X.2}
    (φ : F ⟶ G) (h : ∀ x : GeometricPoint B S hS X.1,
      Function.Injective (geometricModuleStalkMap B S hS X x φ)) :
    Mono φ := by
  refine (Preadditive.mono_iff_isZero_kernel φ).mpr ?_
  refine (isZero_iff_subsingleton_geometricModuleStalk B S hS X (kernel φ)).mpr fun x ↦
    subsingleton_of_forall_eq 0 fun z ↦ ?_
  have hz : geometricModuleStalkMap B S hS X x (kernel.ι φ) z = 0 :=
    (map_eq_zero_iff _ (h x)).mp
      (geometricModuleStalkMap_comp_apply_eq_zero B S hS X x _ _ (kernel.condition φ) z)
  exact (map_eq_zero_iff _
    (injective_geometricModuleStalkMap_of_mono B S hS X x (kernel.ι φ))).mp hz

/-- A morphism of `𝒪_X`-modules is a monomorphism if and only if it is injective on all geometric
stalks. -/
theorem mono_iff_injective_geometricModuleStalkMap {F G : Modules.{u, u} B S hS X.1 X.2}
    (φ : F ⟶ G) :
    Mono φ ↔ ∀ x : GeometricPoint B S hS X.1,
      Function.Injective (geometricModuleStalkMap B S hS X x φ) :=
  ⟨fun _ x ↦ injective_geometricModuleStalkMap_of_mono B S hS X x φ,
    mono_of_injective_geometricModuleStalkMap B S hS X φ⟩

/-- A morphism of `𝒪_X`-modules that is surjective on all geometric stalks is an epimorphism. -/
theorem epi_of_surjective_geometricModuleStalkMap {F G : Modules.{u, u} B S hS X.1 X.2}
    (φ : F ⟶ G) (h : ∀ x : GeometricPoint B S hS X.1,
      Function.Surjective (geometricModuleStalkMap B S hS X x φ)) :
    Epi φ := by
  refine (Preadditive.epi_iff_isZero_cokernel φ).mpr ?_
  refine (isZero_iff_subsingleton_geometricModuleStalk B S hS X (cokernel φ)).mpr fun x ↦
    subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨w, rfl⟩ := surjective_geometricModuleStalkMap_of_epi B S hS X x (cokernel.π φ) z
  obtain ⟨v, rfl⟩ := h x w
  exact geometricModuleStalkMap_comp_apply_eq_zero B S hS X x _ _ (cokernel.condition φ) v

/-- A morphism of `𝒪_X`-modules is an epimorphism if and only if it is surjective on all geometric
stalks. -/
theorem epi_iff_surjective_geometricModuleStalkMap {F G : Modules.{u, u} B S hS X.1 X.2}
    (φ : F ⟶ G) :
    Epi φ ↔ ∀ x : GeometricPoint B S hS X.1,
      Function.Surjective (geometricModuleStalkMap B S hS X x φ) :=
  ⟨fun _ x ↦ surjective_geometricModuleStalkMap_of_epi B S hS X x φ,
    epi_of_surjective_geometricModuleStalkMap B S hS X φ⟩

end Stalkwise

end AlgebraicGeometry.Space
