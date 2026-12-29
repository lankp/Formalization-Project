/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentDegrees/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# The one-dimensional components of a scheme of dimension at most one

Let `X` be a scheme whose topological Krull dimension is at most one. Stacks Tag 0AYW expresses
the degree of a finite locally free sheaf on `X` as the multiplicity-weighted sum of its degrees
on the one-dimensional irreducible components of `X`, taken with their reduced induced scheme
structure. This file builds the geometry that statement rests on: the components themselves,
their multiplicities, and the facts that make each component a proper curve over the base.

Components are indexed by their generic points, i.e. by the set `genericPointsOne X` of points
whose closure is an irreducible component of dimension exactly one.

## Main definitions

* `DCAG.AlgebraicGeometry.ComponentDegrees.genericPointsOne`: the generic points of the
  one-dimensional irreducible components of a scheme.

## Main results

* `isNoetherian_of_isProper_over_field` and `finite_genericPointsOne`: a scheme proper over a
  field is Noetherian, hence has only finitely many one-dimensional components, which is what
  makes the sum of Tag 0AYW finite.

## Implementation notes

`genericPointsOne`, `reducedComponent`, `reducedComponentι` and `componentMultiplicity` restate,
in library vocabulary, definitions introduced with the statements of Tags 0AYU and 0AYW; those
modules cannot be imported here, so the definitions are reproduced. They carry no Stacks attribute:
nothing of either tag's tagged content is proved in this file. The uniqueness half of Tag 01J3 is
`AlgebraicGeometry.Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme`, which this
file uses rather than restating.

`reducedComponent` and `reducedComponentι` are `abbrev`s, not `def`s, so that
`Scheme.IdealSheafData.subscheme` lemmas and the properness instance apply to them without a
bridging lemma.

The component formula of Tag 0AYW itself is **not** proved, here or in the companion files
`Rank` and `Degree`; no Stacks attribute for Tag 0AYW is attached anywhere. The formula reduces
to the Euler-characteristic theory of coherent sheaves on a proper scheme over a field, and the
library has that theory's vocabulary (`AlgebraicGeometry.cohomologyOverField`,
`AlgebraicGeometry.eulerCharacteristic`, `AlgebraicGeometry.curveDegree`) but none of its
theorems. Specifically, the argument of Tag 0AYW needs, and the library does not have: the
dévissage of a coherent sheaf on a Noetherian scheme into pushforwards of ideal sheaves on
integral closed subschemes (Tag 01YF); coherence of a finite locally free sheaf and of the
structure sheaf (Tag 01XZ); additivity of the Euler characteristic along a short exact sequence
(Tag 08AA); the Euler characteristic of a tensor product on a proper curve and on a
zero-dimensional support (Tags 0AYV and 0AYT); cohomology of a pushforward along a finite
morphism (Tag 089W); and the projection formula (Tags 01E8 and 0FZE). It also needs Tag 0AYU,
the invariance of the degree under a morphism inducing isomorphisms on the local rings at the
generic points of the one-dimensional components, which is the first reduction step of the
source proof.

## References

* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
* [Stacks Project, Tag 0AYU](https://stacks.math.columbia.edu/tag/0AYU)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace DCAG.AlgebraicGeometry.ComponentDegrees

universe u

/-- Generic points of the one-dimensional irreducible components of a scheme. -/
def genericPointsOne (X : Scheme.{u}) : Set X :=
  {x | x ∈ genericPoints X ∧ topologicalKrullDim (closure ({x} : Set X)) = 1}

/-- Membership of `genericPointsOne`, spelled out. The body of `genericPointsOne` is not
exposed, so this is the only way a later module can use its defining property. -/
theorem mem_genericPointsOne_iff {X : Scheme.{u}} {x : X} :
    x ∈ genericPointsOne X ↔
      x ∈ genericPoints X ∧ topologicalKrullDim (closure ({x} : Set X)) = 1 :=
  Iff.rfl

/-- The support of the kernel ideal sheaf of a closed immersion with integral source is the
closure of the image of the generic point. -/
theorem support_ker_eq_closure_genericPoint {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] :
    i.ker.support = closure ({i (genericPoint Z)} : Set X) := by
  rw [Scheme.Hom.support_ker]
  calc
    closure (Set.range i.base) = Set.range i.base :=
      i.isClosedEmbedding.isClosed_range.closure_eq
    _ = i.base '' Set.univ := Set.image_univ.symm
    _ = i.base '' closure ({genericPoint Z} : Set Z) := by
      rw [genericPoint_closure, Set.image_univ]
    _ = closure (i.base '' ({genericPoint Z} : Set Z)) :=
      (i.isClosedEmbedding.closure_image_eq _).symm
    _ = closure ({i (genericPoint Z)} : Set X) := by
      congr 1
      ext x
      simp

/-- The image of a closed immersion with integral source is the closure of the image of the
generic point. -/
theorem range_eq_closure_genericPoint {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] :
    Set.range i.base = closure ({i (genericPoint Z)} : Set X) := by
  rw [← support_ker_eq_closure_genericPoint i, Scheme.Hom.support_ker]
  exact i.isClosedEmbedding.isClosed_range.closure_eq.symm

/-- A scheme proper over a field is Noetherian. -/
theorem isNoetherian_of_isProper_over_field (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact (isNoetherian_iff X).2 ⟨inferInstance, inferInstance⟩

end DCAG.AlgebraicGeometry.ComponentDegrees
