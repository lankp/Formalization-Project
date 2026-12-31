/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentDegrees/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# One-dimensional components of a scheme

The one-dimensional irreducible components of a scheme are given by their generic points. A closed
integral subscheme is the closure of the image of its generic point, and a scheme proper over a
field is Noetherian.

## Main definitions

* `DCAG.AlgebraicGeometry.ComponentDegrees.genericPointsOne`: the generic points of the
  one-dimensional irreducible components of a scheme.

## Main results

* `DCAG.AlgebraicGeometry.ComponentDegrees.range_eq_closure_genericPoint`: the image of a closed
  immersion with integral source is the closure of the image of the generic point.
* `DCAG.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field`: a scheme proper
  over a field is Noetherian.

## References

* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
* [Stacks Project, Tag 0AYU](https://stacks.math.columbia.edu/tag/0AYU)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace DCAG.AlgebraicGeometry.ComponentDegrees

universe u

/-- The generic points of the one-dimensional irreducible components of a scheme. -/
def genericPointsOne (X : Scheme.{u}) : Set X :=
  {x | x ∈ genericPoints X ∧ topologicalKrullDim (closure ({x} : Set X)) = 1}

/-- A point lies in `genericPointsOne X` if and only if it is a generic point of `X` and its closure
has dimension one. -/
theorem mem_genericPointsOne_iff {X : Scheme.{u}} {x : X} :
    x ∈ genericPointsOne X ↔
      x ∈ genericPoints X ∧ topologicalKrullDim (closure ({x} : Set X)) = 1 :=
  Iff.rfl

/-- The image of a closed immersion with integral source is the closure of the image of the generic
point. -/
theorem range_eq_closure_genericPoint {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] :
    Set.range i.base = closure ({i (genericPoint Z)} : Set X) := by
  rw [← Set.image_univ, ← genericPoint_closure Z, ← i.isClosedEmbedding.closure_image_eq,
    Set.image_singleton]

/-- The support of the kernel ideal sheaf of a closed immersion with integral source is the closure
of the image of the generic point. -/
theorem support_ker_eq_closure_genericPoint {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] :
    i.ker.support = closure ({i (genericPoint Z)} : Set X) := by
  rw [Scheme.Hom.support_ker, ← range_eq_closure_genericPoint]
  exact i.isClosedEmbedding.isClosed_range.closure_eq

/-- A scheme proper over a field is Noetherian. -/
theorem isNoetherian_of_isProper_over_field (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact (isNoetherian_iff X).2 ⟨inferInstance, inferInstance⟩

end DCAG.AlgebraicGeometry.ComponentDegrees
