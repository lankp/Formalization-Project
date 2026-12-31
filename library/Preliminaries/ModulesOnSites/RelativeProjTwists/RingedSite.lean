/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjTwists/RingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# Ringed sites

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.CategoryTheory

universe u v w

/-- A ringed site: a category with a Grothendieck topology and a sheaf of commutative rings. -/
@[sga "4 IV 11.1.1" "special case"]
structure RingedSite where
  /-- The underlying category. -/
  C : Type u
  [category : Category.{v} C]
  /-- The Grothendieck topology on the underlying category. -/
  J : GrothendieckTopology C
  /-- The structure sheaf. -/
  O : Sheaf J CommRingCat.{w}

attribute [instance] RingedSite.category

namespace RingedSite

/-- The structure sheaf of a ringed site as a sheaf of rings. -/
abbrev ringSheaf (X : RingedSite.{u, v, w}) : Sheaf X.J RingCat.{w} := by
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

/-- The ringed site of the open subsets of a scheme. -/
abbrev ofScheme (X : AlgebraicGeometry.Scheme.{u}) : RingedSite.{u, u, u} where
  C := X.Opens
  J := Opens.grothendieckTopology X
  O := X.sheaf

end RingedSite

end DCAG.CategoryTheory
