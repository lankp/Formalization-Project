/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/NodalUnramifiedSingularSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Constructible.MeetConstructible
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.AlgebraicCurves.NodeStalkCharacterization
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.StandardSmooth
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberDimension
public import SchemeTheory.MorphismsOfSchemes.Syntomic.LocalCompleteIntersection
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.Defs.Dimension.Formula
public import SchemeTheory.Varieties.Defs.Fibre
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Curves over a field as morphisms of relative dimension one

The only fibre of a scheme over a field is the scheme itself, so its relative dimension is its
dimension.

## Main results

* `DCAG.Curves.relativeDimension_one_of_equidimensional`: an equidimensional scheme of dimension
  one, locally of finite type over a field `k`, is of relative dimension one over `Spec k`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.Curves

/-- An equidimensional scheme of dimension one, locally of finite type over a field, is of relative
dimension one over it. -/
theorem relativeDimension_one_of_equidimensional (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ AlgebraicGeometry.Spec (.of k)) [LocallyOfFiniteType f]
    (hequi : Equidimensional X) (hdim : topologicalKrullDim X = 1) :
    RelativeDimension f 1 := by
  intro s _
  have : Subsingleton (AlgebraicGeometry.Spec (.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hpre : f.base ⁻¹' {s} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  let e : f.fiber s ≃ₜ X :=
    (f.fiberHomeo s).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ X))
  refine ⟨Equidimensional.of_homeomorph e hequi, ?_⟩
  rw [IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph, hdim]
  norm_num

end DCAG.Curves

end
