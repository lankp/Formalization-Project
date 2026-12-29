/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/SubcategoryRingedTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.EssentiallySmallSite
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.SemiRepresentable.Family.Flat
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.Stacks.StructureSheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# A full subsite of the site of a category fibred in groupoids, as a ringed topos

Let `p : 𝒳 ⥤ (Sch/S)` be a category fibred in groupoids over the big fppf category of a scheme
`S` in `B`, carrying the site of **Stacks 06TP** for a topology `τ ≤ B.topology`, and let
`P` cut out a full subcategory of `𝒳` whose inclusion is continuous and cocontinuous for the
topology the subcategory inherits (**Stacks 07AK**).

Both sites are then ringed: `𝒳` by the structure sheaf of **Stacks 06TV**, and the subcategory by
its restriction along the inclusion. This file assembles the resulting morphism of ringed topoi
and proves it flat.

The content is the *ringed* half of **Stacks 0788**, stated once for an arbitrary such full
subcategory rather than twice; the two cases the source names, the lisse-étale site and the
flat-fppf site of an algebraic stack, are its two instantiations, in
`StacksFrontier/AlgebraicGeometry/Stacks/LisseEtaleInclusion.lean` and
`StacksFrontier/AlgebraicGeometry/Stacks/FlatFppfInclusion.lean`.

## Implementation notes

The structure sheaf of Stacks 06TV takes its sections in `Type u`, the universe of the schemes of
`B`, while the two sites live in a larger universe. Sheafification at that smaller coefficient
universe is available exactly because both sites are essentially small: for the total category
that is the hypothesis `EssentiallySmall.{u} X`, reduced to a statement about the base and the
fibres by `AlgebraicGeometry.Stack.essentiallySmall_obj`, and for the full subcategory it is then
automatic by `CategoryTheory.essentiallySmall_fullSubcategory`. The same smallness supplies the
pointwise right Kan extensions along which the cocontinuous direct image is computed.

Left exactness of the inverse image is automatic because the inverse image is restriction along
the inclusion on the nose, which is the shape the source's morphism of topoi has.

The identification of the inverse image of a sheaf of commutative rings with its restriction is
`DCAG.Sheaves.ToposPullback.restrictionCommRingNatIso`: transporting the ring operations along
restriction of sheaves of sets *is* restriction of sheaves of rings, with the identity as the
comparison on sections. That is why `subsiteStructureSheafIso_hom_app` is a `rfl`, and it is also
why the morphism of ringed topoi is flat: the inverse-image form of its structure map is that
comparison, an isomorphism, and an isomorphism of sheaves of commutative rings is a flat morphism
by `AlgebraicGeometry.SheafOfModules.isFlatMap_of_isIso`.

The explicit universe arguments on `restrictionCommRingNatIso`, on
`CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat`, on
`AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat` and on
`AlgebraicGeometry.SheafOfModules.sheafULift` are needed: the universe of the sections and the
two universes of the site are independent here, and without them elaboration of those statements
leaves universe constraints of the form `u =?= max v w` unsolved.

## References

* [Stacks Project, Tag 04JB](https://stacks.math.columbia.edu/tag/04JB)
* [Stacks Project, Tag 06TP](https://stacks.math.columbia.edu/tag/06TP)
* [Stacks Project, Tag 06TV](https://stacks.math.columbia.edu/tag/06TV)
* [Stacks Project, Tag 0788](https://stacks.math.columbia.edu/tag/0788)
* [Stacks Project, Tag 07AK](https://stacks.math.columbia.edu/tag/07AK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.Stack

universe u v w

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : Type v} [Category.{w} X] (p : X ⥤ BigFppfOver B S hS) (hp : p.IsFiberedInGroupoids)
  (τ : GrothendieckTopology B.Schemes) (hτ : τ ≤ B.topology) (P : ObjectProperty X)

section

variable [EssentiallySmall.{u} X]

/-- A full subcategory of an essentially small category is essentially small. -/
instance essentiallySmall_subsite : EssentiallySmall.{u} P.FullSubcategory :=
  essentiallySmall_fullSubcategory P

end

end AlgebraicGeometry.Stack

end
