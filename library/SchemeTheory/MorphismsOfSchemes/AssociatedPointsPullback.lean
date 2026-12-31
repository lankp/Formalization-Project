/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ConstructibleAssociatedPoints05KR.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap

/-!
# Associated points of a pullback

## Main results

* `DCAG.Divisors.associatedPoints_congr`: isomorphic modules have the same associated points.
* `DCAG.Divisors.associatedPoints_pullback_comp`: the associated points of the pullback along a
  composite are those of the iterated pullback. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open scoped Set.Notation

universe u

namespace DCAG.Divisors

/-! ### Associated points of a pullback of modules -/

section Pullback

variable {X Y Z : Scheme.{u}}

/-- Isomorphic sheaves of modules have the same associated points. -/
theorem associatedPoints_congr {F G : X.Modules} (e : F ≅ G) :
    associatedPoints F = associatedPoints G :=
  Set.Subset.antisymm (associatedPoints_subset_of_mono e.hom)
    (associatedPoints_subset_of_mono e.inv)

/-- The associated points of the pullback of a module along `a ≫ b` are those of the pullback along
`a` of its pullback along `b`. -/
theorem associatedPoints_pullback_comp (a : X ⟶ Y) (b : Y ⟶ Z) (F : Z.Modules) :
    associatedPoints ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj F)) =
      associatedPoints ((Scheme.Modules.pullback (a ≫ b)).obj F) :=
  associatedPoints_congr ((Scheme.Modules.pullbackComp a b).app F)

end Pullback

end DCAG.Divisors

end
