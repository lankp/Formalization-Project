/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Admissible
public import SchemeTheory.Divisors.StrictTransform
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# The strict transform as a scheme over the blowup, and its module

`library/SchemeTheory/Divisors/StrictTransform.lean` constructs, for a scheme `X` over
`S` and a quasi-coherent sheaf of ideals `ℐ` on `S`, the strict transform
`DCAG.Blowup.strictTransform f ℐ` as a closed subscheme of `X ×_S S'` and the strict
transform `DCAG.Blowup.strictTransformSheaf f ℐ ℱ` of a module as a module on the ambient
`X ×_S S'`. The statements about strict transforms in Stacks tags 080Y, 0815, 081R and 0EV9 all
speak instead of the triple `ℱ'/X'/S'`: the module lives on the strict transform itself and the
structure morphism goes to the blowup `S'`. This file supplies that vocabulary and the
quasi-coherence of the module, and records the two facts about admissible blowups that follow
from finite presentation of the centre.

## Main definitions

* `DCAG.Blowup.strictTransformMap` is the structure morphism `X' ⟶ S'` of the strict
  transform over the blowup.
* `DCAG.Blowup.strictTransformModule` is the strict transform of a module, regarded as a
  module on the strict transform itself rather than on `X ×_S S'`.

## Main results

* `DCAG.Blowup.IsAdmissibleBlowup.isProper`: a `U`-admissible blowup is proper, with no
  hypothesis beyond admissibility.

## Implementation notes

The retrocompactness hypothesis is carried as `QuasiCompact` of the inclusion of
`DCAG.Blowup.exceptionalPullbackCompl`, as in
`DCAG.Blowup.ideal_strictTransformIdeal_of_quasiCompact`, and
`DCAG.Blowup.isRetrocompact_compl_exceptionalPullbackSet` converts it to the form Stacks tag
07ZP is stated in. Stacks obtains it from the second assertion of tag 02OS — the exceptional
divisor is an effective Cartier divisor, so its complement is affine over `S'`, hence
retrocompact — of which only the locally principal half is formalized
(`DCAG.Blowup.isLocallyPrincipal_exceptionalIdeal`). So the hypothesis is explicit, and these
results are *not* tagged `@[stacks 080D]`: tag 080D's definition presupposes quasi-coherence
with no hypothesis, and claiming it with an extra hypothesis would be a weakening.

Quasi-coherence of the quotient is assembled from two closure properties, both of which have to
be fed as terms. `AlgebraicGeometry.supportedSectionsSubmodule_isQuasicoherent` (tag
07ZP) is stated for `AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule`, while
`DCAG.Blowup.strictTransformSheaf` is built from
`AlgebraicGeometry.SheafOfModules.supportedSectionsSubmodule`. The two agree by `rfl`, but not
reducibly, so instance search does not carry a hypothesis stated for one across to the other;
the cokernel instance is therefore `@`-applied with the submodule spelled the way tag 07ZP
spells it, and the conclusion reaches `strictTransformSheaf` because that is an `abbrev`.

Properness is `DCAG.Blowup.IsAdmissibleBlowup.isProper_of_fg` fed with the finite generation
of the centre's ideals, which is what `DCAG.Flatness.finitePresentation_subschemeι_iff` — the
affine-local half of Stacks tag 01TV — extracts from finite presentation of the centre.

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080K](https://stacks.math.columbia.edu/tag/080K)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
* [Stacks Project, Tag 07ZP](https://stacks.math.columbia.edu/tag/07ZP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Blowup

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℐ : S.IdealSheafData)

/-- The structure morphism `X' ⟶ S'` of the strict transform of `X` over the blowup of `S` in
`ℐ`: the closed immersion into `X ×_S S'` followed by the projection `pr_{S'}`. -/
def strictTransformMap : strictTransform f ℐ ⟶ blowUp ℐ :=
  strictTransformι f ℐ ≫ blowUpPullbackToBlowUp f ℐ

/-- The strict transform of a module, regarded as a module on the strict transform `X'` of `X`
rather than on the ambient base change `X ×_S S'`: the pullback of
`DCAG.Blowup.strictTransformSheaf` along the closed immersion `X' ⟶ X ×_S S'`. This is the
module of the triple `ℱ'/X'/S'` that Stacks tags 080Y and 0815 speak about. -/
def strictTransformModule (ℱ : X.Modules) : (strictTransform f ℐ).Modules :=
  (Scheme.Modules.pullback (strictTransformι f ℐ)).obj (strictTransformSheaf f ℐ ℱ)

/-- A `U`-admissible blowup is proper. -/
theorem IsAdmissibleBlowup.isProper {X X' : Scheme.{u}} {U : X.Opens} {g : X' ⟶ X}
    (h : IsAdmissibleBlowup U g) : IsProper g := by
  obtain ⟨I, hfp, -, e, he⟩ := h
  exact IsAdmissibleBlowup.isProper_of_fg e he
    ((DCAG.Flatness.finitePresentation_subschemeι_iff I).mp hfp)

end DCAG.Blowup

end
