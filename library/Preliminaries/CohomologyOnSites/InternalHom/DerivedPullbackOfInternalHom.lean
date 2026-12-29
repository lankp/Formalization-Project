/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedPullbackOfInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurrying
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
import Preliminaries.Tags.StacksAttribute

/-!
# Derived pullback and the internal hom in the derived category

Let `h : (Sh(C), O) ⟶ (Sh(C'), O')` be a morphism of ringed topoi and let `K`, `L` be objects of
`D(O')`. **Stacks 08JF** asserts a canonical map

`Lh^* RSheafHom(K, L) ⟶ RSheafHom(Lh^* K, Lh^* L)`

in `D(O)`, and this file constructs it by the three steps of the source.

By the tensor–internal-Hom bijection of Stacks 08J8 such a map is the same thing as a map
`Lh^* RSheafHom(K, L) ⊗^L_O Lh^* K ⟶ Lh^* L`. The source of that arrow is
`Lh^*(RSheafHom(K, L) ⊗^L_{O'} K)` by the monoidality of derived pullback, Stacks 07A4, so it
suffices to construct `RSheafHom(K, L) ⊗^L_{O'} K ⟶ L` and apply `Lh^*`; and that evaluation
map is the arrow corresponding to the identity of `RSheafHom(K, L)` under Stacks 08J8 again.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomCounit`: the evaluation map
  `RSheafHom(K, L) ⊗^L_O K ⟶ L`, the arrow corresponding to the identity of `RSheafHom(K, L)`
  under Stacks 08J8. It is the counit of that bijection, the companion of the unit
  `AlgebraicGeometry.RingedSite.derivedDiagonal`.

## Main results

Stacks 08JF asserts nothing about the map beyond its existence and the construction above — in
particular no functoriality in `K` or `L` and no compatibility with composition of morphisms of
ringed topoi — so the three definitions are the whole of it, and there is no separate theorem to
prove. Each map is pinned by its definition rather than by a characterising equation: it *is*
the composite the source prescribes, so it is not an unconstrained morphism of its type. The
equation `derivedCurryHomEquiv … (derivedPullbackSheafHomMap …) = derivedPullbackSheafHomPairing
…`, which holds by `AddEquiv.apply_symm_apply`, cannot be stated: elaborating the coercion of
the morphism-group `AddEquiv` of Stacks 08J8 at these arguments exhausts the recursion depth,
and raising the recursion limit is a workaround this development does not accept. The same
limitation is recorded for the unit in the implementation notes of
`StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedDiagonal`.

## Implementation notes

A ringed topos and a ringed site carry the same data, and both the derived internal Hom of
Stacks 0A97 and the bijection of Stacks 08J8 are stated for a ringed site, so they are read off
the presenting ringed sites `AlgebraicGeometry.RingedTopos.toRingedSite` of the two ringed
topoi; the derived pullback of Stacks 06YY and the comparison of Stacks 07A4 are stated for the
ringed topoi themselves. Nothing is transported: the two structures have the same structure
sheaf, hence the same sheaf of rings and the same category of modules.

The two sides also present the derived tensor product of Stacks 06YU differently — the
internal-Hom side through `DCAG.SheafOfModules.derivedTensorProductFunctor` of a ringed site,
the pullback side through `DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor` of a
structure sheaf — and those are two independent choices of one and the same bifunctor up to
isomorphism. `AlgebraicGeometry.RingedSite.derivedTensorObjIso` identifies them, and it appears
exactly twice: once on the target topos, to read the evaluation map at the bifunctor Stacks 07A4
is stated for, and once on the source topos, to read the pairing at the bifunctor Stacks 08J8 is
stated for.

The hypothesis `hmos` that the continuous functor presenting `h` is a morphism of sites is not a
weakening. `AlgebraicGeometry.RingedToposSiteHom` asks only for continuity, and the inverse
image along a merely continuous functor need not be exact, so such an `h` need not present a
morphism of topoi at all; `hmos` is what makes it one. It is carried for the same reason, and in
the same shape, by Stacks 07A4 in this development.

Both ringed topoi are taken at `RingedTopos.{u, u, u}`, so that the object, morphism and
section universes agree and the sites are small. This narrowing is not chosen here: it is the
one carried by Stacks 07A4 and by Stacks 08J8 in this development, which inherit it in turn
from the K-flat resolutions of Stacks 06YS behind the derived tensor product of Stacks 06YU.
The derived categories' own hom universe is the standard one.

## References

* [Stacks Project, Tag 08JF](https://stacks.math.columbia.edu/tag/08JF)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSite

variable (Z : RingedSite.{u, u, u})
  [HasSheafify Z.J AddCommGrpCat.{u}]
  [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.O).obj M).Additive]
  [∀ (A B : CochainComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Z.O)) ℤ),
    HomologicalComplex.HasMapBifunctor A B (DCAG.SheafOfModules.Tensor.sheafTensor Z.O)
      (ComplexShape.up ℤ)]

/-- The evaluation map `RSheafHom(K, L) ⊗^L_O K ⟶ L` on a ringed site: the morphism
corresponding to the identity of `RSheafHom(K, L)` under the tensor–internal-Hom bijection of
Stacks 08J8. It is the counit of that bijection, as `derivedDiagonal` is its unit. -/
def derivedSheafHomCounit
    (K L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor Z).obj
        (((derivedSheafHomBifunctor Z).obj (op K)).obj L)).obj K ⟶ L :=
  derivedCurryHomEquiv Z (((derivedSheafHomBifunctor Z).obj (op K)).obj L) K L (𝟙 _)

end AlgebraicGeometry.RingedSite

end
