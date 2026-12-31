/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GeometricallyReducedCohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization

/-!
# Geometrically reduced curves are Cohen–Macaulay

A reduced locally Noetherian scheme of dimension at most one is Cohen–Macaulay: a reduced scheme
satisfies Serre's condition `(S₁)`, which in dimension at most one says that every local ring has
depth equal to its dimension.  In particular a geometrically reduced curve over a field is
Cohen–Macaulay.

## Main results

* `AlgebraicGeometry.isCohenMacaulay_of_isReduced_of_topologicalKrullDim_le_one`: a reduced
  locally Noetherian scheme of dimension at most one is Cohen–Macaulay.
* `AlgebraicGeometry.isCohenMacaulay_of_geometricallyReduced_of_topologicalKrullDim_le_one`: a
  geometrically reduced scheme of dimension at most one, locally of finite type over a field, is
  Cohen–Macaulay.

## References

* [Stacks Project, Tag 0E1G](https://stacks.math.columbia.edu/tag/0E1G)
* [Stacks Project, Tag 031R](https://stacks.math.columbia.edu/tag/031R)
* [Stacks Project, Tag 0344](https://stacks.math.columbia.edu/tag/0344)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A reduced locally Noetherian scheme of dimension at most one is Cohen–Macaulay. -/
@[ega "IV 5.7.8" "more general", ega "IV 6.11.9" "partial"]
theorem isCohenMacaulay_of_isReduced_of_topologicalKrullDim_le_one (X : Scheme.{u})
    [IsLocallyNoetherian X] [IsReduced X] (hX : topologicalKrullDim X ≤ 1) :
    IsCohenMacaulay X := by
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk] at hX
  refine (isCohenMacaulay_iff_forall_hasPropertySk X).2 fun k ↦
    (hasPropertySk_iff X k).mpr fun x ↦ ?_
  have hdim : ringKrullDim (X.presheaf.stalk x) ≤ (1 : WithBot ℕ∞) :=
    (le_iSup (fun y : X ↦ ringKrullDim (X.presheaf.stalk y)) x).trans hX
  have hS₁ := (hasPropertySk_iff X 1).mp
    ((isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero X).mp inferInstance).1 x
  rw [Nat.cast_one, min_eq_right hdim] at hS₁
  exact (min_le_right _ _).trans hS₁

/-- A geometrically reduced scheme over a field is reduced. -/
@[ega "IV 4.6.1" "(b) ⇒ (e)", ega "IV 7.3.9" "more general"]
theorem isReduced_of_geometricallyReduced {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [GeometricallyReduced f] : IsReduced X :=
  GeometricallyReduced.geometrically_isReduced (𝟙 (Spec (.of k))) (𝟙 X) f (.id_horiz f)

/-- A geometrically reduced scheme of dimension at most one, locally of finite type over a field,
is Cohen–Macaulay. -/
@[stacks 0E1G "the inclusion read on a curve over a field, the curves being the objects of the \
  stack parametrized by a field-valued point", ega "IV 5.7.8" "special case"]
theorem isCohenMacaulay_of_geometricallyReduced_of_topologicalKrullDim_le_one {k : Type u}
    [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [GeometricallyReduced f]
    [LocallyOfFiniteType f] (hX : topologicalKrullDim X ≤ 1) :
    IsCohenMacaulay X :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsReduced X := isReduced_of_geometricallyReduced f
  isCohenMacaulay_of_isReduced_of_topologicalKrullDim_le_one X hX

end AlgebraicGeometry

end
