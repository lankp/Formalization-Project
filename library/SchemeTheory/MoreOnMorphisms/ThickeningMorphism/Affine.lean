/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ThickeningMorphism/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Filtration
public import SchemeTheory.MoreOnMorphisms.Pushout.ThickeningPushout
public import SchemeTheory.MoreOnMorphisms.Thickenings.Affine

/-!
# Affineness and integrality across a morphism of thickenings

For a morphism of thickenings — a commutative square

```
X --φ.left--→ S
|             |
i             j
↓             ↓
X' -φ.right-→ S'
```

whose horizontal arrows `i` and `j` are thickenings — the morphism `φ.left` of closed subschemes
is affine exactly when the morphism `φ.right` of ambient schemes is affine, and likewise for
integrality. These are parts (1) and (5) of [Stacks Project, Tag 09ZV].

Both rest on the fact that a thickening matches the affine opens of the closed subscheme with the
affine opens of the ambient scheme: an open of the ambient scheme is affine if and only if its
inverse image is, which is [Stacks Project, Tag 06AD] read over an arbitrary open. Integrality is
then affineness together with universal closedness, the latter already available for a morphism of
thickenings.

## Main results

* `DCAG.Thickenings.isAffineOpen_iff_isAffineOpen_preimage`: an open of the ambient scheme of a
  thickening is affine exactly when its inverse image in the closed subscheme is.

## Implementation notes

The square is a `CategoryTheory.Arrow.Hom`, so its commutativity is the field `w` and no separate
hypothesis is needed; the identity it gives between inverse images along the two paths of the
square is the only way it enters.

Affine opens of the two schemes of a thickening are matched by
`DCAG.Thickenings.IsThickening.opensCongr`, whose inverse is taking inverse images; so the
quantification over affine opens of `S` in `AlgebraicGeometry.IsAffineHom` is turned into one
over affine opens of `S'` by passing to the matching open, and conversely by taking inverse
images.

## Part (9), quasi-affineness

Part (9) is the one part of [Stacks Project, Tag 09ZV] that is **not** claimed here, and the two
implications are in very different states.

The implication `φ.right` quasi-affine `⟹` `φ.left` quasi-affine is proved, as
`DCAG.Thickenings.isQuasiAffineHom_left_of_right`, and carries no tag attribute. It is the
elementary one: the inverse image of an affine open of `S'` is quasi-affine, and the inverse image
of the matching affine open of `S` is a closed subscheme of it, so
`AlgebraicGeometry.Scheme.IsQuasiAffine.of_isAffineHom` applies.

The source assembles part (9) out of the affine-open correspondence and
[Stacks Project, Tag 0B7L] — for a closed immersion that is a homeomorphism on points, the ambient
scheme is quasi-affine if and only if the closed subscheme is. That assembly is carried out here,
in both directions, with Tag 0B7L split into its two implications:

* *ambient `⟹` closed subscheme* is `DCAG.Thickenings.isQuasiAffine_of_isQuasiAffine_ambient`,
  proved unconditionally and carrying the corresponding clause of Tag 0B7L. It is what
  `DCAG.Thickenings.isQuasiAffineHom_left_of_right` is the relative form of.
* *closed subscheme `⟹` ambient* is isolated here as the `Prop`
  `DCAG.Thickenings.QuasiAffineAscendsAlongThickening`, and
  `DCAG.Thickenings.isQuasiAffineHom_left_iff_right_of_ascends` derives the whole of part (9)
  from that one statement and nothing else. It is proved — by the limit argument of
  [Stacks Project, Tag 09MW] — in
  `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ThickeningMorphism/QuasiAffineLimit.lean`, which
  is
  where part (9) and the whole of Tag 0B7L are therefore registered. No declaration in *this* file
  claims part (9), because every statement here either carries that `Prop` as a hypothesis or is
  only one implication of it.

What blocks the missing implication, and how far it is reduced here. The source's route is
[Stacks Project, Tag 01QE] — a scheme is quasi-affine exactly when its structure sheaf is ample,
`DCAG.Ample.isQuasiAffine_iff_isAmple` — read through the converse half of
[Stacks Project, Tag 09MS]: it is ampleness of `𝒪_{X'}` that has to ascend. In this repository
that half is available only for a locally Noetherian ambient scheme and granted the cohomological
lift `DCAG.AmpleClosedImmersion.SectionsLiftAfterPower`, as
`DCAG.AmpleSurjectiveThickening.isQuasiAffine_of_sectionsLiftAfterPower`, and
[Stacks Project, Tag 09MW] is the limit argument the source uses to remove the Noetherian
hypothesis there.

Neither hypothesis is needed to state the residue, and that is what is done here. At `L = 𝒪` a
global section of a tensor power is a global function and its nonvanishing locus a basic open, and
the affine opens of the two schemes of a thickening already correspond
(`DCAG.Thickenings.isAffineOpen_iff_isAffineOpen_preimage`), so the transport of ampleness that
Tag 09MS performs is free. What is left is
`DCAG.Thickenings.AffineBasicOpenLiftsAlongThickening`: for a thickening `k : Y ⟶ Y'` with `Y`
quasi-affine, every affine basic open `Y_r` of a global function is the inverse image of a basic
open of a global function on `Y'`. The ascent is derived from exactly that, for arbitrary schemes,
by `DCAG.Thickenings.quasiAffineAscendsAlongThickening_of_affineBasicOpenLifts`, so the
Noetherian hypothesis and the limit argument of Tag 09MW play no part in the reduction.

Of that residue, the *filtration* step of the source's argument is also carried out here. The
residue composes along a thickening — `DCAG.Thickenings.AffineBasicOpenLifts.comp`, which costs
nothing because what is lifted is an open and not a power of a function — so along the filtration
by the powers of the ideal sheaf it reduces, for a finite-order thickening, to the case of a
first-order one: `DCAG.Thickenings.affineBasicOpenLifts_of_isFirstOrderThickening`.

The square-zero case that remained is **proved**, in
`library/SchemeTheory/CohomologyOfSchemes/MoreMorphisms/ThickeningMorphism/QuasiAffineAscent.lean`,
as
`DCAG.Thickenings.affineBasicOpenLifts_of_isFirstOrderThickening_of_isQuasiAffine`, and without
cohomology: the obstruction to lifting `r` is a class in `H¹` of the ideal sheaf, but the Čech
cocycle representing it is handled directly by the two localization statements over an affine open
— `AlgebraicGeometry.exists_eq_pow_mul_of_isAffineOpen` and
`AlgebraicGeometry.exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact` — so neither
[Stacks Project, Tag 01XR] in degree one nor [Stacks Project, Tag 09MR] is needed. Together with
the filtration that gives the residue for every **finite-order** thickening, hence part (9) over a
locally Noetherian ambient scheme
(`DCAG.Thickenings.isQuasiAffineHom_left_iff_right_of_isLocallyNoetherian`), where a thickening
is automatically of finite order.

What is left for part (9) as the source states it is therefore a thickening of which no power of
the ideal sheaf vanishes, which exists only over an ambient scheme that is not locally Noetherian.
The filtration does not reach it — if `𝒥 ⊆ ℐ` and `ℐ / 𝒥` are nilpotent then so is `ℐ` — and the
source's route there is the limit argument of [Stacks Project, Tag 09MW].

## References

* [Stacks Project, Tag 09ZV](https://stacks.math.columbia.edu/tag/09ZV)
* [Stacks Project, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD)
* [Stacks Project, Tag 01WM](https://stacks.math.columbia.edu/tag/01WM)
* [Stacks Project, Tag 0B7L](https://stacks.math.columbia.edu/tag/0B7L)
* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
* [Stacks Project, Tag 09MS](https://stacks.math.columbia.edu/tag/09MS)
* [Stacks Project, Tag 09MW](https://stacks.math.columbia.edu/tag/09MW)
* [Stacks Project, Tag 01XR](https://stacks.math.columbia.edu/tag/01XR)
* [Stacks Project, Tag 09MR](https://stacks.math.columbia.edu/tag/09MR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace DCAG.Thickenings

universe u

/-- **An open of the ambient scheme of a thickening is affine exactly when its inverse image
is.** The inverse image of an affine open along a closed immersion is affine, and conversely a
thickening restricts to a thickening over any open, so [Stacks Project, Tag 06AD] — a thickening
of an affine scheme is affine, `DCAG.Thickenings.isAffine_of_isThickening` — applies to that
restriction.

No tag attribute: [Stacks Project, Tag 06AD] is the statement for the whole scheme, and it is
registered on `DCAG.Thickenings.isAffine_of_isThickening`. -/
theorem isAffineOpen_iff_isAffineOpen_preimage {X X' : Scheme.{u}} {i : X ⟶ X'}
    (hi : IsThickening i) (U : X'.Opens) :
    IsAffineOpen U ↔ IsAffineOpen (i ⁻¹ᵁ U) := by
  have : IsClosedImmersion i := hi.1
  refine ⟨fun hU ↦ hU.preimage i, fun hU ↦ ?_⟩
  have : IsAffine (i ⁻¹ᵁ U).toScheme := hU
  exact isAffine_of_isThickening (hi.morphismRestrict U)

end DCAG.Thickenings

end
