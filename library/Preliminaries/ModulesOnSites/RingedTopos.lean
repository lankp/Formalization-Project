/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Sites.Whiskering
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ringed topoi

## Main definitions

* `AlgebraicGeometry.RingedTopos`: a ringed topos, given by a site with a sheaf of commutative
  rings.
* `AlgebraicGeometry.RingedTopos.Topos`: the category of sheaves of sets.

## References

* [Stacks, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace AlgebraicGeometry

/-- A ringed topos is given by a site with a sheaf of commutative rings. -/
@[stacks 01D3 "part (1): ringed topoi",
  sga "4 Vbis 1.3.1" "absolute case (D = pt)",
  sga "4 IV 11.1.1" "ringed topos"]
structure RingedTopos.{v₁, u₁, w₁} where
  /-- The category of the site. -/
  C : Type u₁
  /-- Morphisms in the site. -/
  [category : Category.{v₁} C]
  /-- The topology of the site. -/
  J : GrothendieckTopology C
  /-- The structure sheaf and its commutative ring operations. -/
  O : Sheaf J CommRingCat.{w₁}

attribute [instance] RingedTopos.category

namespace RingedTopos

/-- The category of sheaves of sets on the site. -/
abbrev Topos (X : RingedTopos.{v, u, w}) := Sheaf X.J (Type w)

/-- The functor that sends a sheaf of commutative rings to the underlying sheaf of sets. -/
noncomputable abbrev forgetRing (X : RingedTopos.{v, u, w}) :=
  sheafCompose X.J (forget CommRingCat.{w})

end RingedTopos

end AlgebraicGeometry
