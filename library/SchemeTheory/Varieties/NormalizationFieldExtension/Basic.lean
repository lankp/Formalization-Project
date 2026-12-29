/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationFieldExtension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.Functorial
public import SchemeTheory.Varieties.Curve.Normalization

/-!
# Normalization and extension of the ground field: the comparison through generic points

Let `X` be a scheme locally of finite type over a field `k`, and let `K/k` be an extension of
fields. Writing `X_K` for the base change of `X`, there is a canonical morphism from the
normalization of `X_K` to the base change of the normalization of `X`. That comparison morphism
is `AlgebraicGeometry.normalizationBaseChangeComparison`, and it, the base change
`AlgebraicGeometry.baseChangeNormalization` of the normalization morphism, and the
identification of the two projections out of the fibre product are in
`SchemeTheory.Varieties.NormalizationBaseChange.Basic`, which this file imports.

What is added here is the intermediate layer of that construction, in a form that does not
mention flatness. A morphism carrying generic points to generic points induces a morphism of
the coproducts of the spectra of the residue fields at the generic points (Tag 035M), and
functoriality of relative normalization (Tag 035J) turns that into a morphism of normalizations
(Tag 035N). Specialized to the projection `X_K ⟶ X` these give the two named components of the
comparison morphism, which the fibre-product projection formulas refer to.

## Main definitions

* `AlgebraicGeometry.Scheme.genericPointResidueSpectrumMap` is the morphism of generic-point
  residue spectra induced by a morphism carrying generic points to generic points. Unlike
  `AlgebraicGeometry.Scheme.Hom.genericPointResidueSpectrumMap` it takes the generic-point
  condition as an explicit hypothesis rather than deducing it from an instance of `Flat`, so it
  does not depend on how that condition was established.
* `AlgebraicGeometry.specMapAlgebraMap` is the morphism of affine spectra induced by an
  extension of the ground ring.

## Implementation notes

Schemes over a field are objects of the over category and base change is `Over.pullback`, so
the base change of `X` along `K/k` is `pullback X.hom (Spec.map (CommRingCat.ofHom
(algebraMap k K)))`. Local finite type over a field supplies the finiteness of irreducible
components of quasi-compact opens that the normalization of Tag 035N requires; that is
`AlgebraicGeometry.finite_irreducibleComponents_of_locallyOfFiniteType`.

Several proofs below are written in term mode. The reason is that
`AlgebraicGeometry.Scheme.genericPointResidueSpectrum` is a semireducible definition wrapping a
coproduct, so a goal produced by `CategoryTheory.Limits.Sigma.hom_ext` is well typed only at
default transparency; `rw` and `simp` cannot operate on it, while term-level composition can.

No `@[stacks 0C3N]` attribute is attached in this file: the four assertions of the tag that are
formalized all sit on declarations in
`SchemeTheory.Varieties.NormalizationBaseChange.Basic`.

## References

* [Stacks Project, Tag 0C3N](https://stacks.math.columbia.edu/tag/0C3N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The morphism of affine spectra induced by an extension of the ground ring. -/
public noncomputable abbrev specMapAlgebraMap (k K : Type u) [CommRing k] [CommRing K]
    [Algebra k K] : Spec (.of K) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

section BaseChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (X : Over (Spec (.of k)))

/-- The morphism from the generic-point residue spectrum of a scheme is quasi-separated. -/
local instance quasiSeparatedFromGenericPointResidueFields' (Z : Scheme.{u}) :
    QuasiSeparated (Scheme.fromGenericPointResidueFields Z) :=
  Scheme.quasiSeparatedFromGenericPointResidueFields Z

variable [LocallyOfFiniteType X.hom] in
/-- For a scheme locally of finite type over a field, the morphism from its generic-point residue
spectrum is quasi-compact. -/
local instance quasiCompactFromGenericPointResidueFields_left :
    QuasiCompact (Scheme.fromGenericPointResidueFields X.left) :=
  Scheme.quasiCompactFromGenericPointResidueFields X.left
    (finite_irreducibleComponents_of_locallyOfFiniteType k X.hom)

variable [LocallyOfFiniteType X.hom] in
/-- For a scheme locally of finite type over `k`, the morphism from the generic-point residue
spectrum of its base change to `K` is quasi-compact. -/
local instance quasiCompactFromGenericPointResidueFields_baseChange :
    QuasiCompact (Scheme.fromGenericPointResidueFields
      (pullback X.hom (specMapAlgebraMap k K))) :=
  Scheme.quasiCompactFromGenericPointResidueFields _
    (finite_irreducibleComponents_of_locallyOfFiniteType K
      (pullback.snd X.hom (specMapAlgebraMap k K)))

end BaseChange

end AlgebraicGeometry
