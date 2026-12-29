/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjTwists/RingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# Ringed sites, and the ringed site of a scheme

A *ringed site* is a site together with a sheaf of commutative rings on it. This file defines
that notion, the underlying sheaf of (not necessarily commutative) rings over which sheaves of
modules on it are taken, and the ringed site attached to a scheme: the site of its open subsets
with the Zariski topology and its structure sheaf. The sheaf of rings of the ringed site of a
scheme `X` is `AlgebraicGeometry.Scheme.ringCatSheaf` on the nose, so sheaves of modules on it are
objects of `X.Modules`.

## Main definitions

* `DCAG.CategoryTheory.RingedSite`: a site with a sheaf of commutative rings.
* `DCAG.CategoryTheory.RingedSite.ringSheaf`: its structure sheaf with commutativity
  forgotten, over which sheaves of modules on it are indexed.
* `DCAG.CategoryTheory.RingedSite.ofScheme`: the ringed site of a scheme.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
* [Stacks Project, Tag 062R](https://stacks.math.columbia.edu/tag/062R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.CategoryTheory

universe u v w

/-- A ringed site: a category with a Grothendieck topology and a sheaf of commutative rings. -/
@[sga "4 IV 11.1.1" "special case"]
public structure RingedSite where
  /-- The underlying category. -/
  C : Type u
  [category : Category.{v} C]
  /-- The Grothendieck topology on the underlying category. -/
  J : GrothendieckTopology C
  /-- The structure sheaf. -/
  O : Sheaf J CommRingCat.{w}

attribute [instance] RingedSite.category

namespace RingedSite

/-- The structure sheaf of a ringed site with commutativity forgotten, the sheaf of rings over
which sheaves of modules on the ringed site are indexed. -/
public abbrev ringSheaf (X : RingedSite.{u, v, w}) : Sheaf X.J RingCat.{w} := by
  let : PreservesLimitsOfSize.{v, max u v}
      (forget₂ CommRingCat.{w} RingCat.{w}) := {
    preservesLimitsOfShape := fun {J} _ ↦ {
      preservesLimit := fun {F} ↦ {
        preserves := fun {c} hc ↦ by
          have : HasLimit (F ⋙ forget CommRingCat.{w}) :=
            ⟨_, isLimitOfPreserves (forget CommRingCat.{w}) hc⟩
          have : Small.{w} (F ⋙ forget CommRingCat.{w}).sections :=
            (Types.hasLimit_iff_small_sections _).mp inferInstance
          have : Small.{w} ((F ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ⋙
              forget RingCat.{w}).sections := ‹Small.{w} (F ⋙ forget CommRingCat.{w}).sections›
          exact (preservesLimit_of_createsLimit_and_hasLimit F
            (forget₂ CommRingCat.{w} RingCat.{w})).preserves hc } } }
  let : X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) :=
    hasSheafCompose_of_preservesLimitsOfSize X.J
  exact (sheafCompose X.J (forget₂ CommRingCat.{w} RingCat.{w})).obj X.O

/-- The ringed site of a scheme: the site of its open subsets with the Zariski topology,
carrying its structure sheaf. -/
public abbrev ofScheme (X : AlgebraicGeometry.Scheme.{u}) : RingedSite.{u, u, u} where
  C := X.Opens
  J := Opens.grothendieckTopology X
  O := X.sheaf

end RingedSite

end DCAG.CategoryTheory

end
