/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LeibnizDerivation/Universal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Vanishing

/-!
# The canonical morphism `Ω_{X/S} ⟶ C_Δ` of [Stacks, Tag 08S2]

`SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Basic` proved the four derivation axioms
for the conormal class `DCAG.LeibnizDerivation.cls` of `p₂^♯ b - p₁^♯ b`. This file assembles
them into a derivation, feeds it to the universal property of the sheaf of relative
differentials, and proves that the resulting morphism satisfies the generator formula of
[Stacks, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2) at *every* open of the coborder
neighbourhood of the diagonal admitting the tag's two containments — not only at the canonical
chart the derivation is built from.

The passage from the tag's arbitrary auxiliary open `V` to the canonical chart is a
*restriction*: `le_chart_preimage_self` says `V ≤ chart f (Δ.liftCoborder ⁻¹ᵁ V)`, and the two
have the same preimage, so the restriction map of the conormal sheaf involved is the same
morphism of opens on both sides. No independence-of-the-auxiliary-open statement is used, and
neither is the statement that the quotient map kills the square of the ideal.

## Main definitions

* `DCAG.LeibnizDerivation.comorphismDerivation`: the derivation of `𝒪_X` along the comorphism
  of `f` with values in the conormal sheaf of the diagonal, built from `cls_add`, `cls_mul`,
  `cls_restrict` and `cls_app_eq_zero`.
* `DCAG.LeibnizDerivation.structuralDerivation`: the same, read along the structural map
  `f⁻¹𝒪_S ⟶ 𝒪_X`, which is the form the universal property consumes.
* `DCAG.LeibnizDerivation.toConormal`: **the canonical morphism
  `Ω_{X/S} ⟶ C_Δ`.**

## Main results

* `DCAG.LeibnizDerivation.toConormal_d`: `toConormal` sends `d b` to `cls f U b`.

## Route

`DCAG.AlgebraicGeometry.AffineDifferentialsIso.toStructuralDerivation`
(`library/SchemeTheory/MorphismsOfSchemes/AffineDifferentialsIso/Vanishing.lean`) converts a
derivation
along the comorphism into one along the structural map; the underlying additive maps and the
Leibniz and restriction data are unchanged, and only the vanishing condition is transported.
`AlgebraicGeometry.SheafOfModules.universalDerivation_isUniversal`
(`library/Preliminaries/SheavesOfModules/Differentials.lean`, tag 08RM) then gives the morphism
and its uniqueness.

The generator formula is `DCAG.Conormal.Locality.conormalQuotientMap_restrict` applied to
`le_chart_preimage_self`, with the two sections of the ideal sheaf matched by
`DCAG.Conormal.Locality.idealSheaf_section_injective`: the restriction of the canonical ideal
section to `V` has the same image in the structure sheaf as the tag's `x`, which is
`DCAG.DiagonalDerivation.diagonalDelta_eq`.

## What is not done

**`toConormal` is not shown to be an isomorphism.** That is the remaining content of
[Stacks, Tag 08S2] and it is a separate, affine-local matter: the two named missing statements
are an affine comparison

  `DCAG.LeibnizDerivation.affineConormalIsoKaehler`, giving, for an affine open `U ≤ f ⁻¹ᵁ V`
  with `V` an affine open of `S`, an isomorphism
  `(DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.obj (.op U) ≅`
  `CommRingCat.KaehlerDifferential (f.appLE V U hUV)` carrying `cls f U b` to
  `CommRingCat.KaehlerDifferential.d b`,

and then

  `DCAG.LeibnizDerivation.isIso_toConormal`, that `toConormal f` is an isomorphism,

both intended for `library/SchemeTheory/MorphismsOfSchemes/LeibnizDerivation/Affine.lean`. The
second
follows from the first together with
`DCAG.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso` (tag
01UT, proved) and
`DCAG.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_restrict` (proved). The first is the
open one: its sheaf-level half is
`DCAG.Conormal.AffineShape.conormalSheafRestrictIsoAffineModel` and its ring-level half is
`DCAG.Conormal.AffineModel.exists_idealSheafΓIsoCotangent` together with
`DCAG.DiagonalConormal.kaehlerDifferential_eq_cotangent` and
`DCAG.DiagonalConormal.toCotangent_one_tmul_sub_tmul_one`, but no generator formula is
available for the first of those, and the comparison of the two scalar actions that its own
module docstring records as missing is exactly what carrying `cls` across it needs.

## Vocabulary

The module of relative differentials and the universal relative derivation of Stacks Tag 01US are
`AlgebraicGeometry.Scheme.Hom.relativeDifferentials` and
`AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation`
(`SchemeTheory.MorphismsOfSchemes.Differentials.Relative`); the conormal sheaf of Stacks
Tag 01R2 is `DCAG.Conormal.conormalSheaf` and the quotient map of Stacks Tag 01R3 is
`DCAG.Conormal.conormalQuotientMap`; the ideal sheaf of Stacks Tag 01C2 is
`DCAG.ClosedImmersion.idealSheaf`.

No `stacks` attribute is attached. Under the covering-set rule the bare label of
[Stacks, Tag 08S2] is carried by the comparison *isomorphism*, which is not constructed here,
and its "canonical quotient formula" label is carried by a statement about that isomorphism's
hom; `toConormal_d_eq_quotientMap` is that statement for the canonical morphism, which is not
the same assertion.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
* [Stacks Project, Tag 08RM](https://stacks.math.columbia.edu/tag/08RM)
* [Stacks Project, Tag 01US](https://stacks.math.columbia.edu/tag/01US)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.LeibnizDerivation

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- `cls` vanishes on the image of `Γ(S, V)` in `Γ(X, f ⁻¹ᵁ V)`. -/
theorem cls_app_eq_zero (V : S.Opens) (a : Γ(S, V)) :
    cls f (f ⁻¹ᵁ V) ((f.app V).hom a) = 0 := by
  refine Eq.trans (congrArg (cls f (f ⁻¹ᵁ V)) (congr($(Scheme.Hom.app_eq_appLE f) a))) ?_
  exact cls_appLE_eq_zero f V (f ⁻¹ᵁ V) le_rfl a

/-- **The canonical derivation of [Stacks, Tag 08S2], along the comorphism of `f`.** Its value
on a section `b` of `𝒪_X` over `U` is the conormal class of `p₂^♯ b - p₁^♯ b`, formed over the
canonical open `chart f U`. The four axioms are `cls_add`, `cls_mul`, `cls_restrict` and
`cls_app_eq_zero`. -/
noncomputable def comorphismDerivation :
    PresheafOfModulesOfCommRing.Derivation
      (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val f.c where
  d {W} := AddMonoidHom.mk' (cls f W.unop) (cls_add f W.unop)
  d_mul {_} a b := cls_mul f _ a b
  d_map {_ _} g x := (cls_restrict f g.unop.le x).symm
  d_app {W} a := cls_app_eq_zero f W.unop a

/-- **The canonical derivation of [Stacks, Tag 08S2], along the structural map
`f⁻¹𝒪_S ⟶ 𝒪_X`.** This is the single input that the universal property of the sheaf of
relative differentials consumes;
`DCAG.AlgebraicGeometry.AffineDifferentialsIso.toStructuralDerivation` transports the
vanishing condition. -/
noncomputable def structuralDerivation :
    SheafOfModules.SheafDerivation (inverseImageStructureMap f)
      (DCAG.Conormal.conormalSheaf (pullback.diagonal f)) :=
  DCAG.AlgebraicGeometry.AffineDifferentialsIso.toStructuralDerivation f
    (DCAG.Conormal.conormalSheaf (pullback.diagonal f)) (comorphismDerivation f)

/-- The universal property of the relative differentials, applied to the canonical
derivation. -/
theorem existsUnique_toConormal :
    ∃! g : Scheme.Hom.relativeDifferentials f ⟶
        DCAG.Conormal.conormalSheaf (pullback.diagonal f),
      ((Scheme.Hom.universalRelativeDerivation f).postcomp g.val :
          SheafOfModules.SheafDerivation (inverseImageStructureMap f)
            (DCAG.Conormal.conormalSheaf (pullback.diagonal f))) =
        structuralDerivation f :=
  SheafOfModules.universalDerivation_isUniversal (inverseImageStructureMap f)
    (DCAG.Conormal.conormalSheaf (pullback.diagonal f)) (structuralDerivation f)

/-- **The canonical morphism `Ω_{X/S} ⟶ C_Δ` of [Stacks, Tag 08S2].** -/
noncomputable def toConormal :
    Scheme.Hom.relativeDifferentials f ⟶
      DCAG.Conormal.conormalSheaf (pullback.diagonal f) :=
  (existsUnique_toConormal f).choose

/-- **The defining property of `toConormal`:** it sends `d b` to the conormal class of
`p₂^♯ b - p₁^♯ b`. -/
theorem toConormal_d (U : X.Opens) (b : Γ(X, U)) :
    ((toConormal f).val.app (.op U)).hom
        ((Scheme.Hom.universalRelativeDerivation f).d b) = cls f U b :=
  PresheafOfModulesOfCommRing.Derivation.congr_d (existsUnique_toConormal f).choose_spec.1 b

end DCAG.LeibnizDerivation

end
