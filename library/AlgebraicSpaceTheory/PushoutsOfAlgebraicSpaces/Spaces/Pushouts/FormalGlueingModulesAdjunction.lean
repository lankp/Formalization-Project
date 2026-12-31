/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/FormalGlueingModulesAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCoherence
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Descent.GermSourceAndTarget.Flat

/-!
# Mates of transport along an equality of morphisms

## Main results

* `AlgebraicGeometry.Space.conjugateEquiv_eqToHom_modulePullback`: the mate of the transport of
  inverse images of modules along an equality of morphisms is the transport of direct images

## References

* [Stacks Project, Tag 0AEY](https://stacks.math.columbia.edu/tag/0AEY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The mate of the transport of inverse images along an equality of morphisms is the transport of
direct images. -/
theorem conjugateEquiv_eqToHom_modulePullback {X Y : AlgebraicSpaces B S hS} {p q : X ⟶ Y}
    (h : p = q) :
    conjugateEquiv (modulePullbackAdjunction B S hS p) (modulePullbackAdjunction B S hS q)
        (eqToHom (congrArg (fun g : X ⟶ Y ↦ modulePullback B S hS g) h).symm) =
      eqToHom (congrArg (fun g : X ⟶ Y ↦ modulePushforward B S hS g) h) := by
  cases h
  simp

end AlgebraicGeometry.Space
