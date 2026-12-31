/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleSectionsInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Monomorphisms of modules are injective on sections

## Main results

* `AlgebraicGeometry.Space.injective_val_app_of_mono`: a monomorphism of modules on an algebraic
  space is injective on the sections over every étale chart.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A monomorphism of `𝒪_F`-modules is injective on the sections over every étale chart. -/
theorem injective_val_app_of_mono {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hF : IsAlgebraicSpace B S hS F} {M N : Modules.{u, u} B S hS F hF} (p : M ⟶ N) [Mono p]
    (U : (SmallEtale B S hS F)ᵒᵖ) :
    Function.Injective (p.val.app U) :=
  DCAG.SheafOfModules.injective_app_of_mono p U

end AlgebraicGeometry.Space
