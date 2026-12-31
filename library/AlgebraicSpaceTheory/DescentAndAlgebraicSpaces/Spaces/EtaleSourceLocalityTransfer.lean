/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSourceLocalityTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.EtaleLocal.Properties
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Unramified morphisms are étale local on the source

## Main results

* `AlgebraicGeometry.Space.isEtaleCovering_pullback_snd`: the base change of an étale covering is
  an étale covering.
* `AlgebraicGeometry.Space.unramified_isLocalAtSource_etale`: being unramified is étale local on
  the source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `{Zᵢ ⟶ X}` be an étale covering family and `f : X' ⟶ X` a morphism of algebraic spaces over
`S`. The projections `Zᵢ ×[X] X' ⟶ X'` form an étale covering family. -/
theorem isEtaleCovering_pullback_snd {I : Type v} {X X' : AlgebraicSpaces B S hS}
    (Zi : I → AlgebraicSpaces B S hS) (gi : ∀ i, Zi i ⟶ X) (f : X' ⟶ X)
    (hcover : IsEtaleCovering B S hS (fun i ↦ (Zi i).1) (fun i ↦ (gi i).hom)) :
    IsEtaleCovering B S hS (fun i ↦ pullback (gi i).hom f.hom)
      (fun i ↦ pullback.snd (gi i).hom f.hom) :=
  ((Topology.hasCoveringStability_etale B S hS).of_isPullback
    (fun i ↦ (AlgebraicSpaces.isPullback_fiberProduct B S hS (gi i) f).flip)
    ⟨X.property, fun i ↦ (Zi i).property, hcover⟩).2.2

/-- **Stacks 06F6.** Being unramified is local on the source for the étale topology on the
algebraic spaces over `S`. -/
@[stacks 06F6]
instance unramified_isLocalAtSource_etale :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsUnramified B S hS f.hom)
      (Topology.precoverage.{u, v} .etale B S hS) :=
  have : MorphismProperty.IsLocalAtSource @_root_.AlgebraicGeometry.Unramified.{u}
      (Topology.schemePrecoverage .etale) :=
    inferInstanceAs (MorphismProperty.IsLocalAtSource @_root_.AlgebraicGeometry.Unramified.{u}
      Scheme.etalePrecoverage)
  Topology.isLocalAtSource_of_schemes B S hS .etale (Topology.hasCoveringStability_etale B S hS)
    (@_root_.AlgebraicGeometry.Unramified.{u})
    Unramified.isEtaleLocalOnSourceAndTarget

end AlgebraicGeometry.Space

end
