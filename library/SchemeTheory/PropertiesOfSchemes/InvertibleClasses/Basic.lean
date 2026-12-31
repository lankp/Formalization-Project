/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleClasses/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import SchemeTheory.Varieties.EulerCharIso.Basic

/-!
# Finite local freeness and degree of invertible modules

An invertible module on a scheme, for the class `DCAG.SheafOfModules.IsInvertible`, is
finite locally free of rank one and of finite presentation. Its degree on a curve is that of a
locally free module of rank one.

## Main results

* `DCAG.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry`: the two classes of finite
  locally free modules agree.
* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible`,
  `AlgebraicGeometry.SheafOfModules.isFinitePresentation_of_isInvertible`: the first two statements
  above.
* `AlgebraicGeometry.invertibleCurveDegree_eq_curveDegree_one`: the statement on degrees.
* `AlgebraicGeometry.invertibleCurveDegree_eq_zero_of_iso_unit`: the degree of the structure sheaf
  is zero.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace DCAG.FiniteLocallyFree

/-- The classes `DCAG.FiniteLocallyFree.IsFiniteLocallyFree` and
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree` agree. -/
theorem isFiniteLocallyFree_iff_algebraicGeometry {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [∀ Y, HasWeakSheafify (J.over Y) AddCommGrpCat.{w}]
    [∀ Y, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} R) :
    IsFiniteLocallyFree.{w, v, u} M ↔
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{w, v, u} M :=
  ⟨fun h ↦ ⟨h.exists_isFiniteLocallyFreeData⟩, fun h ↦ ⟨h.exists_isFiniteLocallyFreeData⟩⟩

end DCAG.FiniteLocallyFree

namespace AlgebraicGeometry.SheafOfModules

/-- An invertible module on a scheme is finite locally free of rank one ([Stacks, Tag 0B8M]). -/
instance (priority := 100) isFiniteLocallyFreeOfRank_one_of_isInvertible (X : Scheme.{u})
    (L : X.Modules) [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    IsFiniteLocallyFreeOfRank.{u, u, u} L 1 :=
  (DCAG.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X L).1 hL

/-- An invertible module on a scheme is of finite presentation. -/
instance (priority := 100) isFinitePresentation_of_isInvertible (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] : L.IsFinitePresentation :=
  have h := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree L 1
  have := (DCAG.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry L).2 h
  DCAG.FiniteLocallyFree.isFinitePresentation L

end AlgebraicGeometry.SheafOfModules

namespace AlgebraicGeometry

/-- The degree of an invertible module on a proper scheme of dimension at most one is its degree as
a locally free module of rank one ([Stacks, Tag 0AYR]). -/
theorem invertibleCurveDegree_eq_curveDegree_one (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    invertibleCurveDegree k f hdim L = curveDegree k f hdim L 1 :=
  invertibleCurveDegree_eq_curveDegree k f hdim L

/-- An invertible module isomorphic to the structure sheaf has degree zero. -/
theorem invertibleCurveDegree_eq_zero_of_iso_unit (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (e : L ≅ SheafOfModules.unit X.ringCatSheaf) :
    invertibleCurveDegree k f hdim L = 0 :=
  have : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (SheafOfModules.unit X.ringCatSheaf) :=
    DCAG.SheafOfModules.isInvertible_unit _ _
  (invertibleCurveDegree_eq_of_iso k f hdim e).trans (sub_self _)

end AlgebraicGeometry
