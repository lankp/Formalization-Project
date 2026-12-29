/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ConstructibleAssociatedPoints05KR.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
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
# Base change of the fibrewise associated-point locus

Let `f : X ⟶ Y` be a morphism of schemes, let `F` be an `𝒪_X`-module and let `U ⊆ X` be an
open subscheme, and write

`E(f, F, U) = {y : Y | Ass(F_y) ⊆ U_y}`

for the locus on the base over which all associated points of the fibre of `F` lie in `U`.
This file proves that `E` is compatible with base change along a morphism `g : Y' ⟶ Y` that
is surjective on stalks:

`E(f', F', U') = g ⁻¹' E(f, F, U)`,

where `f'` is the base change of `f`, `F'` the pullback of `F` and `U'` the inverse image of
`U` along the projection. This is part of the second obligation recorded in
`StacksFrontier/AlgebraicGeometry/Morphisms/ConstructibleAssociatedPointsLocusSpreadOut.lean`,
namely that "the fibrewise containment locus is the preimage of the corresponding locus under
any base change".

The hypothesis is `SurjectiveOnStalks g` rather than nothing at all, because that is what makes
the fibres literally comparable: `g` surjective on stalks makes `κ(g z) ⟶ κ(z)` an isomorphism,
so the fibre of `f'` at `z` is isomorphic to the fibre of `f` at `g z`. For a general `g` the
fibre of `f'` is the fibre of `f` base changed along a nontrivial extension of residue fields,
and the corresponding statement — Stacks 05KQ in full — needs the behaviour of associated
points under an extension of the base field, which is not proved here.

The restriction is therefore a genuine one, and it matters which of the two uses the source
makes of Stacks 05KQ it covers. It covers the spreading-out use: there 05KQ is applied to the
base change of `(f, F, U)` along an irreducible closed subset of the base given its reduced
induced structure, and a closed immersion is surjective on stalks. It does not cover the limit
use: there 05KQ is applied along `Spec A ⟶ Spec A_i` for a finite-type `ℤ`-subalgebra
`A_i ⊆ A`, whose stalk maps are localizations and are not surjective. A morphism inside the
source's class of 05KQ that is excluded here is `Spec ℚ(i) ⟶ Spec ℚ`.

## Main results

* `DCAG.Divisors.associatedPoints_congr`: isomorphic sheaves of modules have the same
  associated points.
* `DCAG.Divisors.associatedPoints_pullback_comp`: the associated points of a pullback along a
  composite are those of the iterated pullback.

## Implementation notes

The comparison morphism on fibres and the two facts about it that are used — that it is an
isomorphism when `g` induces an isomorphism of residue fields, which a morphism surjective on
stalks does, and that it matches the two inverse images of `U` — are the existing
`AlgebraicGeometry.baseChangeFiberMap`, `AlgebraicGeometry.isIso_baseChangeFiberMap` and
`AlgebraicGeometry.preimage_baseChangeFiberMap_eq`. What is added here is the module side.

The module side avoids computing with stalks: an isomorphism of sheaves of modules is a
monomorphism both ways, so Stacks 05AE
(`AlgebraicGeometry.associatedPoints_subset_of_mono`) gives both inclusions at once, and
`Mathlib`'s pseudofunctoriality isomorphism `AlgebraicGeometry.Scheme.Modules.pullbackComp`
supplies the isomorphism. Composing the two pullbacks in the other order is then a rewrite
along an equality of scheme morphisms, which stays inside a proof of a set equality and so
introduces no transport in a data position.

No hypothesis of finite presentation on `f` or on `F` appears: every statement below holds for
an arbitrary morphism and an arbitrary sheaf of modules, and is therefore available under the
hypotheses of Stacks 05KR in particular.

## References

* [Stacks Project, Tag 05AE](https://stacks.math.columbia.edu/tag/05AE)
* [Stacks Project, Tag 05KQ](https://stacks.math.columbia.edu/tag/05KQ)
* [Stacks Project, Tag 05KR](https://stacks.math.columbia.edu/tag/05KR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open scoped Set.Notation

universe u

namespace DCAG.Divisors

/-! ### Associated points of a pullback of modules -/

section Pullback

variable {X Y Z : Scheme.{u}}

/-- Isomorphic sheaves of modules have the same associated points: an isomorphism is a
monomorphism in both directions, so Stacks 05AE applies twice. -/
theorem associatedPoints_congr {F G : X.Modules} (e : F ≅ G) :
    associatedPoints F = associatedPoints G :=
  Set.Subset.antisymm (associatedPoints_subset_of_mono e.hom)
    (associatedPoints_subset_of_mono e.inv)

/-- The associated points of the pullback of a module along a composite `a ≫ b` are those of
the pullback along `b` followed by the pullback along `a`. -/
theorem associatedPoints_pullback_comp (a : X ⟶ Y) (b : Y ⟶ Z) (F : Z.Modules) :
    associatedPoints ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj F)) =
      associatedPoints ((Scheme.Modules.pullback (a ≫ b)).obj F) :=
  associatedPoints_congr ((Scheme.Modules.pullbackComp a b).app F)

end Pullback

end DCAG.Divisors

end
