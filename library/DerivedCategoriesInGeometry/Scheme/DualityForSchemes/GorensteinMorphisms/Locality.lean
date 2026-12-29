/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.BaseChange
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Composition
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Syntomic
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinSchemes.LocalCompleteIntersection
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget

/-!
# Gorenstein morphisms are fppf local on the target and syntomic local on the source

For a morphism of schemes, the property of having locally Noetherian fibres and being Gorenstein
may be checked after an fppf covering of the target, and also after a syntomic covering of the
source.

## Main results

* `AlgebraicGeometry.isGorenstein_iff_of_iso`: Gorensteinness of a scheme is invariant under
  isomorphism.

## Implementation notes

The locally Noetherian condition on the fibres is packaged existentially, because Gorensteinness
of a morphism takes a proof of it as an explicit argument. The existential is harmless: a
Gorenstein scheme is by definition locally Noetherian, so the property is equivalent to flatness
together with Gorensteinness of every fibre, which is
`AlgebraicGeometry.gorensteinWithLocallyNoetherianFibers_iff`.

Locality is `CategoryTheory.MorphismProperty.IsLocalAtTarget`, which bundles isomorphism
invariance, stability under pullback along a member of a covering family, and descent from a
covering family. The pullback and descent halves are parts (1) and (2) of the base-change
statement Tag 0C07; isomorphism invariance comes from the fibre comparison
`AlgebraicGeometry.fiberIsoOfArrowIso`, together with the transport of Gorensteinness of a scheme
along an open immersion.

Source locality is `CategoryTheory.MorphismProperty.IsLocalAtSource`, whose two halves are the two
directions of the composition statement Tag 0C11: a syntomic morphism is Gorenstein by Tag 0C15,
so the composite with a member of a covering family is Gorenstein; and conversely a syntomic
morphism is flat, so Gorensteinness of the composite gives Gorensteinness of the second factor at
every point in the image. The condition on the fibres is handled by base changing the covering
family of the source along the embedding of a fibre, which produces a syntomic — hence fppf —
covering family of that fibre, and then descending local Noetherianity along it with
`AlgebraicGeometry.isLocallyNoetherian_isLocal_fppf`.

Flatness is the first half of the property in the source's decomposition, and is already known to
be fppf local on the target (Tag 02L2, `DCAG.Descent.flat_isLocalAtTarget_fpqc`) and fpqc local
on the source (Tag 036K, `AlgebraicGeometry.flat_isLocalAtSource_fpqc`); both are used through the
comparison of the syntomic, fppf and fpqc precoverages rather than re-proved.

The fibre comparisons `AlgebraicGeometry.isLocallyNoetherian_fiber_pullback_iff`,
`AlgebraicGeometry.fiberIsoOfArrowIso` and `AlgebraicGeometry.fiberCompIso` are shared with the
Cohen–Macaulay form of this lemma, Tag 045V, and are imported from it rather than duplicated.

Unlike the source's own argument, nothing here routes through Tag 0C01 (Gorensteinness of a
*scheme* is syntomic local), which this library does not prove; the fibre-by-fibre statements of
Tags 0C07 and 0C11 are used in its place, so neither result below is conditional.

## References

* [Stacks Project, Tag 0C0A](https://stacks.math.columbia.edu/tag/0C0A)
* [Stacks Project, Tag 0C07](https://stacks.math.columbia.edu/tag/0C07)
* [Stacks Project, Tag 0C11](https://stacks.math.columbia.edu/tag/0C11)
* [Stacks Project, Tag 0C15](https://stacks.math.columbia.edu/tag/0C15)
* [Stacks Project, Tag 02L2](https://stacks.math.columbia.edu/tag/02L2)
* [Stacks Project, Tag 036K](https://stacks.math.columbia.edu/tag/036K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Gorensteinness of a scheme is invariant under isomorphism: an isomorphism and its inverse are
both open immersions, and Gorensteinness passes to the source of an open immersion. -/
public theorem isGorenstein_iff_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    IsGorenstein X ↔ IsGorenstein Y :=
  ⟨fun _ => isGorenstein_of_isOpenImmersion e.inv, fun _ => isGorenstein_of_isOpenImmersion e.hom⟩

end AlgebraicGeometry
