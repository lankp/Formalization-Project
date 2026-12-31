/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureModuleStalkFunctorAtPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleStalkConservative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSitePoint
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The stalk of a module at a geometric point

## Main definitions

* `AlgebraicGeometry.Space.structureModuleStalkFunctorAtPoint`: the functor from the modules on an
  algebraic space $Z$ to the modules over the étale local ring at a geometric point.

## References

* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor $M \mapsto M_{\bar z}$ from the modules on an algebraic space $Z$ to the modules
over the stalk of $\mathcal O_Z$ at a geometric point $\bar z$. -/
def structureModuleStalkFunctorAtPoint (Z : AlgebraicSpaces B S hS)
    (z : GeometricPoint B S hS Z.1) :
    Modules.{u, u} B S hS Z.1 Z.2 ⥤
      ModuleCat.{u} (DCAG.ringFiber (etaleSitePoint B S hS Z.1 z Z.2)
        (smallEtaleRingedTopos B S hS Z).O.obj) :=
  DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS Z.1 z Z.2)
    (smallEtaleRingedTopos B S hS Z).O

end AlgebraicGeometry.Space
