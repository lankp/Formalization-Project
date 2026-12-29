/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBirational/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeGenericPoints
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import Preliminaries.Tags.StacksAttribute

/-!
# Birationality of the normalization morphism

The normalization morphism of a reduced scheme whose quasi-compact opens have finitely many
irreducible components is birational: it matches up the generic points of the irreducible
components and is an isomorphism on the local rings there.

## Main results

* `AlgebraicGeometry.Scheme.genericPointResidueSpectrum_isReduced`: the coproduct of the spectra
  of the residue fields at the generic points of `X` is reduced.
* `AlgebraicGeometry.Scheme.surjectiveOnStalks_fromGenericPointResidueFields`: the canonical
  morphism from that coproduct to `X` is surjective on stalks.

## Implementation notes

Write `f : S ⟶ X` for the canonical morphism from the coproduct `S` of the spectra of the residue
fields at the generic points of `X`, so that the normalization `N` of `X` is the relative
normalization of `X` in `f` and `f = toNormalization ≫ fromNormalization`. Since `f` is injective
with image the generic points of `X`, and every generic point of `N` is in the image of
`toNormalization` (Tag 0AXP), `fromNormalization` is a bijection between generic points. Since
`f` is an isomorphism on stalks and the stalks of the reduced scheme `N` at its generic points are
fields, `fromNormalization` is an isomorphism on the local rings at generic points.

The source states the result for a scheme with globally finitely many irreducible components.
Only the local finiteness condition under which the normalization is defined is used.

## References

* [Stacks Project, Tag 035M](https://stacks.math.columbia.edu/tag/035M)
* [Stacks Project, Tag 0AXP](https://stacks.math.columbia.edu/tag/0AXP)
* [Stacks Project, Tag 0BXC](https://stacks.math.columbia.edu/tag/0BXC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-! ### The coproduct of the generic-point residue spectra -/

/-- The coproduct of the spectra of the residue fields at the generic points of `X` is reduced,
being covered by spectra of fields. -/
instance genericPointResidueSpectrum_isReduced :
    IsReduced (genericPointResidueSpectrum X) := by
  unfold genericPointResidueSpectrum
  have : ∀ i, IsReduced ((sigmaOpenCover
      (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))).X i) := fun η ↦
    inferInstanceAs (IsReduced (Spec (.of (X.residueField η.1))))
  exact IsReduced.of_openCover _
    (sigmaOpenCover (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))))

/-- The canonical morphism from the generic-point residue spectra is surjective on stalks: on each
summand it is `X.fromSpecResidueField`, which is a preimmersion. -/
instance surjectiveOnStalks_fromGenericPointResidueFields :
    SurjectiveOnStalks (fromGenericPointResidueFields X) := by
  unfold fromGenericPointResidueFields
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @SurjectiveOnStalks)
    (sigmaOpenCover (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))))).mpr ?_
  change ∀ η : genericPoints X, SurjectiveOnStalks
    (Sigma.ι (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))) η ≫
      Sigma.desc (fun η : genericPoints X ↦ X.fromSpecResidueField η.1))
  intro η
  rw [Sigma.ι_comp_desc]
  infer_instance

end AlgebraicGeometry.Scheme
