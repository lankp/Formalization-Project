/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalSchemesFpqcCover/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk

/-!
# Flatness of the local scheme at a point
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The canonical morphism `Spec 𝒪_{X, x} ⟶ X` is flat. -/
instance instFlatFromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) :=
  flat_fromSpecStalk X x

end AlgebraicGeometry
