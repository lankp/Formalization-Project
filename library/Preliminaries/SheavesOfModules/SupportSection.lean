/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/SupportSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.SheavesOnSpaces.Basis.ModuleFMap
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Supports of sections of a sheaf of modules

## Main definitions

* `AlgebraicGeometry.RingedSpace.ModuleSheaf.abPresheaf`: the presheaf of abelian groups of a sheaf
  of modules.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.sectionGerm`: the germ at `x ∈ U` of a section over
  `U`.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection`: the support of a section `s` over `U`:
  the set of points of `U` at which the germ of `s` is not zero.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.supp`: the support of a sheaf of modules: the set of
  points at which the stalk is not zero.

## Main results

* `AlgebraicGeometry.RingedSpace.ModuleSheaf.mem_supp_iff`: a point is in the support of `F` if and
  only if it is in the support of a section of `F` over an open set.

## References

* [Stacks Project, Tag 01AU](https://stacks.math.columbia.edu/tag/01AU)
-/

@[expose] public section

universe u

open TopCat CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.RingedSpace.ModuleSheaf

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- The presheaf of abelian groups of a sheaf of modules. -/
noncomputable abbrev abPresheaf (F : ModuleSheaf X) : TopCat.Presheaf Ab X.carrier :=
  F.toPresheaf.presheaf

/-- The germ at `x ∈ U` of a section over `U`. -/
noncomputable def sectionGerm (F : ModuleSheaf X) (U : Opens X.carrier) (x : X.carrier)
    (hx : x ∈ U) (s : F.toPresheaf.obj (Opposite.op U)) : F.abPresheaf.stalk x :=
  (F.abPresheaf.germ U x hx) s

/-- The support of a section `s` over `U`: the set of points of `U` at which the germ of `s` is not
zero. -/
noncomputable def suppSection (F : ModuleSheaf X) (U : Opens X.carrier)
    (s : F.toPresheaf.obj (Opposite.op U)) : Set X.carrier :=
  {x | ∃ hx : x ∈ U, F.sectionGerm U x hx s ≠ 0}

/-- The support of a sheaf of modules: the set of points at which the stalk is not zero. -/
@[ega "0 3.1.6" "Supp(F)"]
noncomputable def supp (F : ModuleSheaf X) : Set X.carrier :=
  {x | ∃ a : F.abPresheaf.stalk x, a ≠ 0}

end AlgebraicGeometry.RingedSpace.ModuleSheaf

namespace AlgebraicGeometry.RingedSpace.ModuleSheaf

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- A point is in the support of `F` if and only if it is in the support of a section of `F` over an
open set. -/
@[stacks 01AU "(4)"]
theorem mem_supp_iff (F : ModuleSheaf X) (x : X.carrier) :
    x ∈ F.supp ↔ ∃ (U : Opens X.carrier) (s : F.toPresheaf.obj (Opposite.op U)),
      x ∈ F.suppSection U s := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨U, hx, s, hs⟩ := F.abPresheaf.exists_germ_eq a
    exact ⟨U, s, hx, fun h ↦ ha (hs.symm.trans h)⟩
  · rintro ⟨U, s, hx, hne⟩
    exact ⟨F.sectionGerm U x hx s, hne⟩

end AlgebraicGeometry.RingedSpace.ModuleSheaf
