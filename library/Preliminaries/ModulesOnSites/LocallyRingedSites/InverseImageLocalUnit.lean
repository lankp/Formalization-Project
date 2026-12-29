/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/InverseImageLocalUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.ModulesOnSites.LocallyRingedSites.LocalUnitConditions
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer

/-!
# The local-unit map of an inverse-image sheaf of rings

The local-unit condition of Stacks 04ES is a condition on sections, and the sections of an
inverse image along a morphism of topoi are not describable. What is describable is the
*categorical* form of the condition — joint epimorphy of the two components of the local-unit
map — and a left adjoint carries a jointly epimorphic pair to a jointly epimorphic pair. This
file identifies the local-unit map of an inverse-image sheaf of rings with the inverse image of
the local-unit map, and deduces that the local-unit condition passes to an inverse image.

The identification is possible because
`DCAG.Sheaves.ToposPullback.pullbackRingSheaf` leaves the underlying sheaf of sets untouched:
`CategoryTheory.Sheaf.ringSheaf (pullbackRingSheaf J Φ R)` *is* `Φ.obj (ringSheaf R)`, and the
ring operations of the inverse image are the ones transported along the sections functors of
`Φ`. So the only comparison map that intervenes is the product comparison of `Φ`, which is an
isomorphism because `Φ` is left exact.

## Implementation notes

The section-level computation rules of
`StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/LocalUnitBranches.lean` are stated
for the sections functors of the site; the ones here are for an arbitrary functor to types
preserving finite products, in the vocabulary of `CategoryTheory.Sheaf.ringMulObj` and its
siblings, because the computation has to be run both for the sections functor of the source
site and for its composition with `Φ`.

## References

* [Stacks Project, Tag 04ES](https://stacks.math.columbia.edu/tag/04ES)
* [Stacks Project, Tag 04H7](https://stacks.math.columbia.edu/tag/04H7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace DCAG.Sheaves.LocalRingedness

universe t w v u w' v' u'

-- Mathlib's instance deriving `HasBinaryProduct (G.obj X) (G.obj Y)` from a preserved
-- product sends the search for `ringSheaf R ⨯ ringSheaf R` into `Sheaf J RingCat`, where it
-- times out.
attribute [-instance]
  CategoryTheory.Limits.instHasBinaryProductObjOfPreservesLimitDiscreteWalkingPairPair

/-! ### The local-unit map of an inverse-image sheaf of rings -/

section Pullback

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  (Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w)) [PreservesFiniteProducts Φ]
  (R : Sheaf K RingCat.{w'})

/-- The unit section of the inverse-image sheaf of rings is the unit of the original sheaf of
rings transported along `Φ`. -/
lemma ringOneObj_pullback (X : Cᵒᵖ) :
    Sheaf.ringOneObj (pullbackRingSheaf J Φ R) (Sheaf.sectionsFunctor J X) =
      Sheaf.ringOneObj R (Φ ⋙ Sheaf.sectionsFunctor J X) :=
  Sheaf.sectionsFunctor_map_ringOneHom (pullbackRingSheaf J Φ R) X default

end Pullback

end DCAG.Sheaves.LocalRingedness

end
