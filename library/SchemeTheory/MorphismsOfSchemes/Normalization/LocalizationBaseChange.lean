/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/LocalizationBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.F6Rank89.IdealSheafStalk
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import Preliminaries.Topology.Sober.Generization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Normalization commutes with base change to a local ring of the base

Let `g : L ⟶ S` be the canonical morphism from the spectrum of a local ring of `S`, and let
`f : W ⟶ S` be any morphism. Then the projection `W ×_S L ⟶ W` is flat and a preimmersion, and
along such a morphism normalization commutes with base change: the normalization of `W ×_S L` is
`W^ν ×_W (W ×_S L)`.

This is the scheme-theoretic form of the statement that integral closure commutes with
localization, [Stacks, Tag 0307]. It is the hypothesis under which the base-change functor of
[Stacks, Tag 0BFU] carries a normalized blowing up to a normalized blowing up.

## Main results

* `AlgebraicGeometry.isNormal_of_flat_preimmersion`: the source of a flat preimmersion with
  normal target is normal.

## Implementation notes

The cartesian square is proved exactly as in the étale case,
`AlgebraicGeometry.isPullback_normalizationSchemeMap_of_etale`: the two mutually inverse
morphisms between `X^ν` and `X ×_Y Y^ν` both come from the universal property of the
normalization of a scheme, [Stacks, Tag 035Q] part (4), and each composite is an identity because
it is a factorization of a morphism having exactly one. Étaleness enters that proof only through
the three facts isolated here — that generic points of irreducible components descend along the
morphism, that the base change of the normalization morphism is normal, and that finiteness of
irreducible components of quasi-compact opens ascends — so the proof is repeated with those as
hypotheses rather than being derived from a common generalization, the étale file being left
untouched.

For a flat preimmersion the first of the three is formal: the morphism is injective and
generalizations lift along it, so a point with no proper generization downstairs has none
upstairs. The second is not formal and is carried as a hypothesis of the general statement; for
`W ×_S L ⟶ W` it holds because the base change of the normalization morphism along it is, after
the comparison isomorphism `pullbackRightPullbackFstIso`, the base change of `L ⟶ S` along
`W^ν ⟶ S`, whose source is therefore the source of a flat preimmersion with normal target. The
third is the generic-point counting argument of
`DCAG.Blowup.finite_irreducibleComponents_blowUp`, extracted here in the form which only uses
that the morphism maps generic points to generic points injectively; a flat preimmersion does so,
whereas `AlgebraicGeometry.finite_irreducibleComponents_of_flat_locallyOfFiniteType` does not
apply, the morphism from the spectrum of a local ring not being locally of finite type.

## References

* [Stacks Project, Tag 0307](https://stacks.math.columbia.edu/tag/0307)
* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
* [Stacks Project, Tag 07TD](https://stacks.math.columbia.edu/tag/07TD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Flat preimmersions -/

/-- The source of a flat preimmersion whose target is a normal scheme is normal: the morphism
induces isomorphisms on local rings. -/
theorem isNormal_of_flat_preimmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [IsPreimmersion f]
    [IsNormal Y] : IsNormal X := by
  refine (isNormal_iff_stalk_normal X).2 fun x => ?_
  have : IsIso (f.stalkMap x) := isIso_stalkMap_of_flat_preimmersion f x
  let e : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x :=
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  have : IsIntegrallyClosed (Y.presheaf.stalk (f x)) := IsNormal.stalk_normal (f x)
  have : IsDomain (X.presheaf.stalk x) := Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv e⟩

end AlgebraicGeometry

end
