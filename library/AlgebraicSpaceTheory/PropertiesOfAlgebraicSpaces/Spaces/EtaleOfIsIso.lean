/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackEquivalenceOfIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence

/-!
# Isomorphisms of algebraic spaces are étale

## Main results

* `AlgebraicGeometry.Space.isEtale_hom_of_isIso`: an isomorphism of algebraic spaces is étale.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An isomorphism of algebraic spaces is étale. -/
theorem isEtale_hom_of_isIso {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) [IsIso f] :
    IsEtale B S hS f.hom :=
  have : IsIso f.hom := Functor.map_isIso (ObjectProperty.ι _) f
  isEtale_of_isIso B S hS f.hom

end AlgebraicGeometry.Space
