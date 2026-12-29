/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/IndQuasiAffineStability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine.QuasiAffineAndImmersion
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine.Characterization

/-!
# Stability properties of ind-quasi-affine morphisms

Ind-quasi-affineness of a scheme is invariant under isomorphism, and
ind-quasi-affineness of a morphism of schemes is invariant under isomorphism of the
source and of the target, stable under restriction of the target to an open subscheme,
automatic when the source is ind-quasi-affine, and implied by quasi-affineness and by
immersions.

## Main results

* `AlgebraicGeometry.Scheme.IsQuasiAffine.of_iso` and
  `AlgebraicGeometry.IsIndQuasiAffine.of_iso` transport quasi-affineness and
  ind-quasi-affineness of a scheme along an isomorphism.

## Implementation notes

An open subscheme is represented by `Scheme.Opens` and its associated scheme by
`Scheme.Opens.toScheme`. Quasi-compactness of an open is expressed as compactness of
its underlying subset, matching `AlgebraicGeometry.IsIndQuasiAffine`. The transport
lemmas are stated for an isomorphism of schemes rather than for a general property
respecting isomorphisms, because they are consumed on concrete comparison
isomorphisms between open subschemes.

## References

* [Stacks Project, Tag 0F1W](https://stacks.math.columbia.edu/tag/0F1W)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Quasi-affineness of a scheme is invariant under isomorphism. -/
theorem Scheme.IsQuasiAffine.of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    [Scheme.IsQuasiAffine Y] : Scheme.IsQuasiAffine X := by
  have : CompactSpace X := (TopCat.homeoOfIso (asIso e.inv.base)).compactSpace
  exact Scheme.IsQuasiAffine.of_isImmersion e.hom

/-- Ind-quasi-affineness of a scheme is invariant under isomorphism. -/
theorem IsIndQuasiAffine.of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    [IsIndQuasiAffine X] : IsIndQuasiAffine Y := by
  constructor
  intro U hU
  let U' : X.Opens := e.hom ⁻¹ᵁ U
  let eU := e.hom.preimageIso U
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have hU' : IsCompact (U' : Set X) := isCompact_iff_compactSpace.mpr
    (TopCat.homeoOfIso (asIso eU.inv.base)).compactSpace
  have : Scheme.IsQuasiAffine U'.toScheme := IsIndQuasiAffine.isQuasiAffine U' hU'
  exact Scheme.IsQuasiAffine.of_iso eU.symm

end AlgebraicGeometry
