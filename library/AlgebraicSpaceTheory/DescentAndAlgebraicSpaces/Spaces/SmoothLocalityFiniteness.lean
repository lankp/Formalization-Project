/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothLocalityFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothSourceLocalityTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SmoothSourceLocalityFiniteness

/-!
# Locality of morphisms locally of finite type and of finite presentation

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFiniteType_isLocalAtTarget_fpqc`: being locally of finite
  type is fpqc local on the base.
* `AlgebraicGeometry.Space.isLocallyOfFiniteType_isLocalAtSource_smooth`,
  `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_isLocalAtSource_smooth`: being locally of
  finite type and being locally of finite presentation are smooth local on the source.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Being locally of finite type is local on the base for the fpqc topology on the algebraic spaces
over `S` ([Stacks, Tag 041S]). -/
@[stacks 041S]
instance isLocallyOfFiniteType_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃X Y : AlgebraicSpaces B S hS⦄ (f : X ⟶ Y) ↦
        IsLocallyOfFiniteType B S hS f.hom)
      (Topology.fpqc.precoverage.{u, v} B S hS) :=
  holdsOnEveryEtaleChart_isLocalAtTarget_fpqc B S hS
    (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget

/-- Being locally of finite type is local on the source for the smooth topology on the algebraic
spaces over `S`. -/
instance isLocallyOfFiniteType_isLocalAtSource_smooth :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        IsLocallyOfFiniteType B S hS f.hom)
      (Topology.precoverage.{u, v} .smooth B S hS) :=
  have : MorphismProperty.IsLocalAtSource @LocallyOfFiniteType.{u}
      (Topology.schemePrecoverage .smooth) :=
    inferInstanceAs (MorphismProperty.IsLocalAtSource @LocallyOfFiniteType.{u}
      (Scheme.precoverage @Smooth.{u}))
  Topology.isLocalAtSource_of_schemes B S hS .smooth (Topology.hasCoveringStability_smooth B S hS)
    (@LocallyOfFiniteType.{u})
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget

/-- Being locally of finite presentation is local on the source for the smooth topology on the
algebraic spaces over `S`. -/
instance isLocallyOfFinitePresentation_isLocalAtSource_smooth :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        IsLocallyOfFinitePresentation B S hS f.hom)
      (Topology.precoverage.{u, v} .smooth B S hS) :=
  have : MorphismProperty.IsLocalAtSource @LocallyOfFinitePresentation.{u}
      (Topology.schemePrecoverage .smooth) :=
    inferInstanceAs (MorphismProperty.IsLocalAtSource @LocallyOfFinitePresentation.{u}
      (Scheme.precoverage @Smooth.{u}))
  Topology.isLocalAtSource_of_schemes B S hS .smooth (Topology.hasCoveringStability_smooth B S hS)
    (@LocallyOfFinitePresentation.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget

end AlgebraicGeometry.Space

end
