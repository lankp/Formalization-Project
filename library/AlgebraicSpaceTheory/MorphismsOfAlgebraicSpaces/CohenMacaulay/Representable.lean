/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/CohenMacaulay/Representable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Descent.Germ.Flat
public import SchemeTheory.Descent.Germ.OfSchemeHom

/-!
# The morphism of germs of a flat morphism of schemes

## Main results

* `AlgebraicGeometry.MorphismOfGerms.isFlat_ofSchemeHom`: a flat morphism of schemes induces flat
  morphisms of germs.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The morphism of germs that a flat morphism of schemes induces at a point of its source is flat.
-/
theorem MorphismOfGerms.isFlat_ofSchemeHom {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    MorphismOfGerms.IsFlat (MorphismOfGerms.ofSchemeHom f x) :=
  ⟨⟨⊤, by simp, X.topIso.hom ≫ f, rfl⟩, rfl, Flat.stalkMap (X.topIso.hom ≫ f) _⟩

end AlgebraicGeometry

end
