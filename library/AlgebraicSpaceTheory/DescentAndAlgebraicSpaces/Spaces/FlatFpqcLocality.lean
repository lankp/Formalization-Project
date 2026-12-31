/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatFpqcLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcTargetLocalityTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# Flat morphisms of algebraic spaces are fpqc local on the source and on the base

## Main results

* `AlgebraicGeometry.Space.isFlat_isLocalAtSource_fpqc`: being flat is fpqc local on the source.
* `AlgebraicGeometry.Space.isFlat_isLocalAtTarget_fpqc`: being flat is fpqc local on the base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v

/-- **Stacks 06ET.** Being flat is local on the source for the fpqc topology on the algebraic
spaces over `S`. -/
@[stacks 06ET]
instance isFlat_isLocalAtSource_fpqc
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsFlat B S hS f.hom)
      (Topology.fpqc.precoverage.{u, v} B S hS) :=
  have : MorphismProperty.IsLocalAtSource @Flat.{u} (Topology.schemePrecoverage .fpqc) :=
    inferInstanceAs (MorphismProperty.IsLocalAtSource @Flat.{u} Scheme.fpqcPrecoverage)
  Topology.isLocalAtSource_of_schemes B S hS .fpqc (Topology.hasCoveringStability_fpqc B S hS)
    (@Flat.{u}) Flat.isEtaleLocalOnSourceAndTarget

/-- **Stacks 041W.** Being flat is local on the base for the fpqc topology on the algebraic spaces
over `S`. -/
@[stacks 041W]
instance isFlat_isLocalAtTarget_fpqc
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsFlat B S hS f.hom)
      (Topology.fpqc.precoverage.{u, v} B S hS) :=
  holdsOnEveryEtaleChart_isLocalAtTarget_fpqc B S hS (@Flat.{u}) Flat.isEtaleLocalOnSourceAndTarget

end AlgebraicGeometry.Space

end
