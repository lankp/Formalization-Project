/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAssociatedChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent

/-!
# The associated module of a scheme module, restricted to an étale chart

Let `Z` be an object of the big fppf site over `S`, with underlying scheme `Z₀`, and `𝒢` a
quasi-coherent `𝒪_{Z₀}`-module. Its associated module `𝒢ᵃ`, as a module on the algebraic space
`h_Z = yoneda.obj Z`, is `AlgebraicGeometry.Space.representedModuleOf Z 𝒢`.

## Main definitions

* `AlgebraicGeometry.Space.representedModuleOf`: `𝒢ᵃ`, on the small étale site of `h_Z`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The module on the algebraic space `h_Z` given by the associated module of an `𝒪_{Z₀}`-module. -/
abbrev representedModuleOf (Z : BigFppfOver B S hS)
    (G : ((BigFppfOver.toScheme B S hS).obj Z).Modules) :
    SheafOfModules.{u} (representedStructureRingSheaf B S hS Z) :=
  (representedSmallEtaleModuleEquivalence B S hS Z).functor.obj
    ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj Z) Z.left.property).obj G)

end AlgebraicGeometry.Space
