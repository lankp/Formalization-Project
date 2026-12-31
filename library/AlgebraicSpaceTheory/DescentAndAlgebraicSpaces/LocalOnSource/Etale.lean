/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/LocalOnSource/Etale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSquares
public import SchemeTheory.Descent.EtaleLocal.QuasiFiniteLocalAtSource
public import SchemeTheory.Descent.EtaleLocal.Properties

/-!
# Étale and locally quasi-finite morphisms are étale local on the source

## Main results

* `AlgebraicGeometry.Space.isEtale_isLocalAtSource_etale`: being étale is étale local on the
  source.
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_isLocalAtSource_etale`: being locally quasi-finite
  is étale local on the source.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 06F4.** Being étale is local on the source for the étale topology on the algebraic
spaces over `S`. -/
@[stacks 06F4]
instance isEtale_isLocalAtSource_etale :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsEtale B S hS f.hom)
      (Topology.etale.precoverage.{u, v} B S hS) := by
  let : MorphismProperty.IsLocalAtSource (@Etale.{u} : MorphismProperty Scheme.{u})
      (Topology.schemePrecoverage .etale) := isLocalAtSource_etalePrecoverage_etale
  have hchart :
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsEtale B S hS f.hom) =
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        HoldsOnEveryEtaleChart B S hS (@Etale.{u} : MorphismProperty Scheme.{u}) f.hom) := by
    funext F G f
    exact propext (isEtale_iff_holdsOnEveryEtaleChart B S hS F.property G.property f.hom)
  rw [hchart]
  exact Topology.isLocalAtSource_of_schemes B S hS .etale
    (Topology.hasCoveringStability_etale B S hS) _ etale_isEtaleLocalOnSourceAndTarget

/-- **Stacks 06F5.** Being locally quasi-finite is local on the source for the étale topology on
the algebraic spaces over `S`. -/
@[stacks 06F5]
instance isLocallyQuasiFinite_isLocalAtSource_etale :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsLocallyQuasiFinite B S hS f.hom)
      (Topology.etale.precoverage.{u, v} B S hS) := by
  let : MorphismProperty.IsLocalAtSource
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
      (Topology.schemePrecoverage .etale) :=
    isLocalAtSource_etalePrecoverage_locallyOfFiniteType_inf_locallyQuasiFinite
  exact Topology.isLocalAtSource_of_schemes B S hS .etale
    (Topology.hasCoveringStability_etale B S hS) _
    locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget

end AlgebraicGeometry.Space

end
