/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Irreducible.GenericPoints
public import Preliminaries.Topology.Sober.Generization
public import SchemeTheory.MorphismsOfSchemes.Normalization.Functorial
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.Varieties.Curve.Normalization

/-!
# Generic points under flat morphisms

A map of sober spaces along which generalizations lift carries generic points of irreducible
components to such points.  Flat morphisms of schemes are of this kind.

## Main results

* `AlgebraicGeometry.mem_genericPoints_of_generalizingMap`
* `AlgebraicGeometry.Scheme.Hom.mem_genericPoints_of_flat`

## References

* [Stacks Project, Tag 0C3N](https://stacks.math.columbia.edu/tag/0C3N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A map along which generalizations lift carries generic points of irreducible components to
generic points of irreducible components. -/
theorem mem_genericPoints_of_generalizingMap
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T0Space S] [T0Space T]
    [QuasiSober S] [QuasiSober T] {f : S → T} (hf : GeneralizingMap f)
    {x : S} (hx : x ∈ genericPoints S) : f x ∈ genericPoints T := by
  refine (mem_genericPoints_iff_forall_specializes_eq (f x)).2 fun y hy ↦ ?_
  obtain ⟨x', hx', rfl⟩ := hf hy
  simp [(mem_genericPoints_iff_forall_specializes_eq x).1 hx x' hx']

namespace Scheme

variable {X Y : Scheme.{u}}

/-- A flat morphism of schemes carries generic points of irreducible components to generic
points of irreducible components. -/
@[ega "IV 2.3.4" "(iii), special case", sga "3 X 5.14.0" "more general"]
theorem Hom.mem_genericPoints_of_flat (f : X ⟶ Y) [Flat f]
    {x : X} (hx : x ∈ genericPoints X) : f x ∈ genericPoints Y :=
  mem_genericPoints_of_generalizingMap (Flat.generalizingMap f) hx

end Scheme

end AlgebraicGeometry

end
