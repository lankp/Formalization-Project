/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffineChartStalkRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChart
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkLocalizationCriterion
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.RingHom.Flat

/-!
# The stalk rings of a Cartesian affine-open chart are localizations of its coordinate rings

This module is the bookkeeping that identifies the abstract ring-theoretic localizations
appearing in the affine reduction of Stacks 0DJ8 with the geometric stalks of the schemes.

Two independent statements are proved.

*The germ map of an affine scheme is a localization.* For `A` a commutative ring and `y` a point
of `Spec A`, the germ map `A ⟶ 𝒪_{Spec A, y}` of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeStalk` exhibits the local
ring as the localization of `A` at the prime `y` names. Consequently the germ map is flat, and a
map of `A`-modules localizes at `y` to its base change along the germ map: a statement about
`LocalizedModule y.asIdeal.primeCompl` can be read as one about `𝒪_{Spec A, y} ⊗_A -`, which is
the ring the pointwise map of Stacks 0DJ7 is stated over.

*A chart's stalk maps are the stalk maps of its ring maps.* For a Cartesian affine-open chart
`ch` of a base-change square of schemes and a point `y` of `Spec 𝒪_{X'}(U')`, the four local
rings of the square of schemes at the four images of `y` are identified, by the stalk maps of the
chart's three open immersions, with the four local rings of `Spec` of the chart's coordinate
rings; under those identifications the four stalk maps of the square of schemes are the four
stalk maps of `Spec` of `ch.a`, `ch.b`, `ch.c`, `ch.d`. Composed with the germ naturality of
`AlgebraicGeometry.specGermRingHom_stalkMap`, this says that the four germ maps
`ch.R ⟶ 𝒪_{Spec ch.R, ·}`, `ch.A ⟶ 𝒪_{Spec ch.A, ·}`, `ch.R' ⟶ 𝒪_{Spec ch.R', ·}`,
`ch.A' ⟶ 𝒪_{Spec ch.A', y}` carry the chart's square of rings to the square of stalk rings.

## Main results

* `AlgebraicGeometry.isLocalization_atPrime_specGermRingHom`: **the germ map is the localization
  at the prime of the point.** `𝒪_{Spec A, y}` is the localization of `A` at `y.asIdeal`.
* `AlgebraicGeometry.flat_specGermRingHom`: the germ map is flat.
* `AlgebraicGeometry.isLocalizedModule_tensorProduct_mk_specGermRingHom`: `𝒪_{Spec A, y} ⊗_A M`
  is the localization of `M` at `y`.
* `AlgebraicGeometry.specGermRingHom_stalkMap`: **the germ maps are natural.** The stalk map of
  `Spec φ` carries the germ map of the source ring to the germ map of the target ring composed
  with `φ`.

## Implementation notes

The germ map of `DerivedTildeStalk` is the inverse of the global sections isomorphism followed by
the germ at `y`, while Mathlib's localization statement is over `StructureSheaf.toStalk`, the
structure map of `A` into the stalk followed by the germ. `Scheme.ΓSpecIso_inv` makes the first
factor of the two the same map, so the two germ maps are equal by `rfl`; everything else here is
read off that.

Points of `Spec A` are taken as `PrimeSpectrum A` rather than as `↥(Spec A)` in the localization
half. The two are the same type, but `y.asIdeal.IsPrime` is only found by instance search for the
first spelling, `Spec.topObj` being a plain definition; a consumer holding a point of `↥(Spec A)`
may pass it unchanged. In the chart half the spelling is reversed — `↥(Spec ·)`, because that is
what `Scheme.Hom.germ_stalkMap` and the `Scheme.Hom.stalkMap` lemmas unify against.

The four comparison maps carry a `TopCat.Presheaf.stalkCongr` factor: the chart's squares
`wU'U`, `wU'V'`, `wU`, `wV'` make the two images of a point agree only propositionally, exactly
as `AlgebraicGeometry.baseStalkMap` does for the square of schemes. The compatibilities for
`ch.c` and for `ch.d` are bare instances of one lemma, `stalkMap_comp_stalkMap_of_comm`; the ones
for `ch.a` and for `ch.b` are the two whose statement mentions a corner reached by two different
routes, so they additionally move a `stalkCongr` factor across a stalk map with
`Scheme.Hom.stalkMap_congr_point` and then merge the specialization maps with
`stalkCongr_hom_comp`.

`stalkCongr_hom_comp` is stated rather than `TopCat.Presheaf.stalkSpecializes_comp` used
directly: `x ⤳ y` unfolds to `nhds x ≤ nhds y` only at default transparency, so a `rewrite`
whose pattern is a composite of `stalkSpecializes` maps reports the motive as ill-typed, while
the same rewrite keyed on `stalkCongr` — whose argument is an `Inseparable` term as written —
goes through.

No tag attribute is placed in this file. Nothing here is a clause of Stacks 0DJ8 or of Stacks
0DJ7: it is the dictionary between the ring-theoretic and the geometric readings of their
statements, and the mathematical content it uses — the stalk of the structure sheaf is a
localization, Stacks 01HR — is Mathlib's.

## References

* [Stacks Project, Tag 01HR](https://stacks.math.columbia.edu/tag/01HR)
* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
* [Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### The germ map of an affine scheme is the localization at the prime of the point -/

section Localization

variable (A : CommRingCat.{u}) (y : PrimeSpectrum (A : Type u))

/-- **The germ map exhibits the local ring as the localization at the prime of the point.** For
`y` a point of `Spec A`, the germ map `A ⟶ 𝒪_{Spec A, y}` makes `𝒪_{Spec A, y}` the localization
of `A` at `y.asIdeal`. This is Mathlib's
`AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk`, read over
`AlgebraicGeometry.specGermRingHom`. -/
theorem isLocalization_atPrime_specGermRingHom :
    letI := (specGermRingHom A y).toAlgebra
    IsLocalization.AtPrime (ToType ((Spec A).presheaf.stalk y)) y.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk (R := (A : Type u)) y

/-- **The germ map is flat**, being a localization. -/
theorem flat_specGermRingHom : RingHom.Flat (specGermRingHom A y) := by
  let := (specGermRingHom A y).toAlgebra
  have := isLocalization_atPrime_specGermRingHom A y
  exact RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (ToType ((Spec A).presheaf.stalk y)) y.asIdeal.primeCompl)

variable {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- **`𝒪_{Spec A, y} ⊗_A M` is the localization of `M` at `y`.** The local ring is a localization
of `A`, and base change along a localization of rings is a localization of modules. -/
theorem isLocalizedModule_tensorProduct_mk_specGermRingHom :
    letI := (specGermRingHom A y).toAlgebra
    IsLocalizedModule y.asIdeal.primeCompl
      (TensorProduct.mk (A : Type u) (ToType ((Spec A).presheaf.stalk y)) M 1) := by
  let := (specGermRingHom A y).toAlgebra
  have := isLocalization_atPrime_specGermRingHom A y
  infer_instance

end Localization

/-! ### The germ maps are natural -/

/-- **The germ maps of two affine schemes are natural in the ring map.** For `φ : B ⟶ C` and `z`
a point of `Spec C`, the germ map of `B` at the image of `z` followed by the stalk map of
`Spec φ` is `φ` followed by the germ map of `C` at `z`. This is Mathlib's
`AlgebraicGeometry.stalkMap_toStalk` read over `AlgebraicGeometry.specGermRingHom`. -/
theorem specGermRingHom_stalkMap {B C : CommRingCat.{u}} (φ : B ⟶ C) (z : Spec C) :
    ((Spec.map φ).stalkMap z).hom.comp (specGermRingHom B (Spec.map φ z)) =
      (specGermRingHom C z).comp φ.hom :=
  congrArg CommRingCat.Hom.hom (stalkMap_toStalk φ z)

end AlgebraicGeometry

end
