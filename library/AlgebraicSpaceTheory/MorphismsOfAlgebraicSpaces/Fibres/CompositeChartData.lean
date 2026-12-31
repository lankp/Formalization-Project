/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/CompositeChartData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeSpaceMapComp
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.SitesAndSheaves.Density
public import SchemeTheory.Descent.Germs.FiberDimension
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Flatness at a point

A flat morphism of algebraic spaces is flat at every point of its source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A flat morphism of algebraic spaces is flat at every point of its source. -/
theorem isFlatAt_of_isFlat
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (hf : IsFlat B S hS f)
    (x : points B S hS X) : IsFlatAt B S hS f x := by
  intro c
  have := hf c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm
  exact (MorphismOfGerms.isFlat_ofSchemeHom_iff _ _).mpr (Flat.stalkMap _ _)

variable {B S hS}

variable (B S hS)

end Space

end AlgebraicGeometry

end
