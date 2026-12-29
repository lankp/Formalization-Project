/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteOverAlgClosedFieldConstant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ConstructiblePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.Tags.StacksAttribute

/-!
# A morphism from an irreducible space to a space finite over an algebraically closed field

Let `K` be an algebraically closed field, let `F` be an algebraic space over `Spec K` which is
*finite* over `Spec K`, and let `C` be an algebraic space over `Spec K` whose point space is
irreducible. This file proves that a morphism `t : C ⟶ F` takes the same value at every
`K`-rational point of `C`.

The reason is that a scheme finite over a field is the spectrum of an Artinian ring, hence has
discrete point space. Three steps:

* the finiteness of `F` over `Spec K`, tested at the base itself, represents `F` by an object
  `V` of the site finite over `Spec K` — the test object is affine, so the base change of `F`
  along the identity of the base, which is `F`, is represented;
* a morphism finite over a field is locally quasi-finite over an Artinian scheme, so `V` is
  locally Artinian and `|V| ≅ |F|` is discrete, in particular Hausdorff; the image of the
  irreducible `|C|` under `|t|` is irreducible, hence a single point;
* two `K`-rational points of `V` lying over the same point of `|V|` coincide, `K` being
  algebraically closed and `V` locally of finite type over `K`
  (`AlgebraicGeometry.ext_of_apply_closedPoint_eq`).

No reducedness of `C` enters: the conclusion is about the *rational points* of `C`, which is
the form in which [Stacks, Tag 0AEM] uses it — the source passes to the algebraic closure
precisely "so we may argue using rational points".

## Main results

* `AlgebraicGeometry.Space.preirreducibleSpace_points_of_isPreirreducible_range_pointsMap`: the
  point space of an immersed subspace whose point set is preirreducible is preirreducible,
  which is how the hypothesis above is met at a closed subspace supported on an irreducible
  closed set.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 0ABJ](https://stacks.math.columbia.edu/tag/0ABJ)
* [Stacks Project, Tag 0AEM](https://stacks.math.columbia.edu/tag/0AEM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Preirreducibility of the point space of an immersed subspace -/

/-- A topological embedding whose image is preirreducible has preirreducible source: the source
is homeomorphic to its image. -/
private theorem preirreducibleSpace_of_isEmbedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {g : α → β} (hg : Topology.IsEmbedding g)
    (h : IsPreirreducible (Set.range g)) : PreirreducibleSpace α :=
  let : PreirreducibleSpace (Set.range g) := Subtype.preirreducibleSpace h
  hg.toHomeomorph.symm.surjective.preirreducibleSpace hg.toHomeomorph.symm.continuous

section Immersion

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **The point space of an immersed subspace whose point set is preirreducible is
preirreducible.** The map on points of an immersion is a topological embedding by
[Stacks, Tag 0ABJ], so the point space of the subspace is homeomorphic to its point set. -/
theorem preirreducibleSpace_points_of_isPreirreducible_range_pointsMap
    (hX : IsAlgebraicSpace B S hS X) (i : Z ⟶ X) (hi : IsImmersion B S hS i)
    (h : IsPreirreducible (Set.range (pointsMap B S hS Z i))) :
    PreirreducibleSpace (points B S hS Z) :=
  preirreducibleSpace_of_isEmbedding
    (isEmbedding_pointsMap_of_isImmersion B S hS hX i hi) h

end Immersion

end AlgebraicGeometry.Space

end
