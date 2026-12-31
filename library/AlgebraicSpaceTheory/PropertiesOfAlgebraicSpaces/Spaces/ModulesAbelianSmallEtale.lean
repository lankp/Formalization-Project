/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedCoheratorGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The category of modules on an algebraic space is abelian

## Main definitions

* `AlgebraicGeometry.Space.modulesAbelianSmallEtale`: the abelian category of the modules on the
  small étale site whose sections lie in the universe of the schemes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The modules on the small étale site of an algebraic space, with sections in the universe of the
schemes, form an abelian category. -/
abbrev modulesAbelianSmallEtale : Abelian (Modules.{u, u} B S hS F hF) :=
  SheafOfModules.instAbelian _

end AlgebraicGeometry.Space
