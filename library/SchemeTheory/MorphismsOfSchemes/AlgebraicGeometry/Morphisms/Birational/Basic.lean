/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Preliminaries.Tags.StacksAttribute

/-!
# Birational morphisms of schemes

A morphism of schemes is *birational* if it induces a bijection from the generic points of the
irreducible components of its source to those of its target, and an isomorphism on the local ring at
each of these points of the source. The usual definition assumes that both schemes have finitely
many irreducible components; here no such hypothesis is made.

## Main definitions

* `AlgebraicGeometry.IsBirational`: a morphism of schemes is birational.

## References

* [EGA I, (2.2.9)]
* [Stacks Project, Tag 01RO](https://stacks.math.columbia.edu/tag/01RO)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes is birational if it induces a bijection on the generic points of the
irreducible components and an isomorphism on the local ring at each such point of the source. The
usual definition assumes that both schemes have finitely many irreducible components; here this is
not assumed. -/
@[stacks 01RO, ega "I 2.2.9", ega "IV 6.15.4" "finitely many comps", ega "I 6.5.5"]
def IsBirational {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  Set.BijOn f (genericPoints X) (genericPoints Y) ∧
    ∀ x : X, x ∈ genericPoints X → IsIso (f.stalkMap x)

/-- A birational morphism bijects the generic points of irreducible components. -/
theorem IsBirational.bijOn {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : IsBirational f) :
    Set.BijOn f (genericPoints X) (genericPoints Y) := hf.1

/-- The map on local rings induced by a birational morphism at a generic point is an
isomorphism. -/
theorem IsBirational.isIso_stalkMap {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsBirational f) (x : X) (hx : x ∈ genericPoints X) : IsIso (f.stalkMap x) := hf.2 x hx

/-- A morphism which bijects generic points and induces isomorphisms on their local rings is
birational. -/
theorem isBirational_of_bijOn_of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hbij : Set.BijOn f (genericPoints X) (genericPoints Y))
    (hstalk : ∀ x : X, x ∈ genericPoints X → IsIso (f.stalkMap x)) :
    IsBirational f := ⟨hbij, hstalk⟩

end AlgebraicGeometry
