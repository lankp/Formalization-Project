/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionPowerCohomology/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.SectionPowerMorphism
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCoveringNumber.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.MayerVietorisStep

/-!
# Tag 01XR in general, from the twisted localization of Tag 09MR

Let `X` be a quasi-compact quasi-separated scheme, `ℒ` an invertible `𝒪_X`-module, `s` a global
section of `ℒ` whose nonvanishing open `X_s` is affine, and `ℱ` a quasi-coherent `𝒪_X`-module.
[Stacks, Tag 01XR] says that every cohomology class of `ℱ` in a positive degree is annihilated
by a power of `s`. This file proves it.

## Main results

* `DCAG.SheafOfModules.exists_mulPow_eq_zero_of_isAffineOpen_nonvanishingOpen`: **the
  conclusion in the `mulPow` spelling** — some `s^k` kills the class, where multiplication by
  `s^k` is `DCAG.Cohomology.TwistedLocalizationMap.mulPow`.

## The argument

`./Basic.lean` records that a positive-degree class restricts to zero on the affine open `X_s`,
and proves the tag only where the cohomology group itself vanishes. What was missing is the
step from "restricts to zero" to "is killed by a power of `s`", and that step is exactly the
injectivity half of [Stacks, Tag 09MR] read on numerators:
`DCAG.Cohomology.TwistedLocalizationMap.RestrictKernelTorsion`, which says that a class of
`H^p(X, ℱ ⊗ ℒ^{⊗ n})` dying on `X ⊓ X_s` is killed by some `s^k`. That statement is proved for
every quasi-compact open of a quasi-separated scheme as
`DCAG.Cohomology.TwistedLocalizationMap.restrictNumerators_of_isCompact`.

The class `ξ` of `H^p(X, ℱ)` is pushed into the twist of degree zero as `mulPow … 0 ξ`, which is
the image of `ξ` under multiplication by `s⁰`. Its restriction to `X ⊓ X_s` lies in
`H^p(X ⊓ X_s, ℱ ⊗ ℒ^{⊗ 0})`, and that group vanishes: `X ⊓ X_s` is `X_s`, which is affine by
hypothesis, and the twist of a quasi-coherent module is quasi-coherent, so the positive-degree
vanishing of [Stacks, Tag 01XB] applies. The numerator statement then produces a `k` with
`s^k · (s⁰ · ξ) = 0`, and
`DCAG.Cohomology.TwistedLocalizationMap.actPow_mulPow` telescopes the two multiplications into
`s^{k + 0} · ξ = 0`.

## Implementation notes

**[Stacks, Tag 09MR] is available.** The general case reduces by [Stacks, Tag 01XB] to
[Stacks, Tag 09MR], which is proved, over every quasi-compact open of a
quasi-separated scheme, as
`DCAG.Cohomology.TwistedLocalizationMap.bijective_canonicalMap_of_isCompact`. Only the
numerator half of it is used here, so the localization itself never appears in this file.

**The affineness of `X ⊓ X_s`** is `top_inf_eq` applied to the hypothesis on `X_s`;
`DCAG.Cohomology.TwistedLocalizationMap.nonvanishingPart X L s ⊤` is `⊤ ⊓ X_s` by definition
and the two opens are equal, not merely isomorphic, so the vanishing transports by rewriting.

**The two spellings of the multiplying morphism agree definitionally.**
`DCAG.Cohomology.TwistedLocalizationMap.twistHom X L s F k` is
`sectionPowerAction … L F k (sectionPowerHom … L s k)`, so the `mulPow` conclusion is the
`IsSectionPowerHom` conclusion at the canonical representative `sectionPowerHom`.

## References

* [Stacks Project, Tag 01XR](https://stacks.math.columbia.edu/tag/01XR)
* [Stacks Project, Tag 09MR](https://stacks.math.columbia.edu/tag/09MR)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open DCAG.Cohomology DCAG.Cohomology.TwistedGradedModule
open DCAG.Cohomology.TwistedLocalizationMap

universe u

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u}) (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf (structureSheafRing X.toRingedSpace).property L]
  (s : L.sections) (F : X.Modules) [F.IsQuasicoherent]

/-- **The degree-zero twist of the ambient open is `X_s` itself.** `nonvanishingPart X L s ⊤` is
`⊤ ⊓ X_s` by definition. -/
theorem nonvanishingPart_top : nonvanishingPart X L s ⊤ = nonvanishingOpen L s :=
  top_inf_eq _

/-- **The cohomology of a twist of `ℱ` on `X ⊓ X_s` vanishes in positive degree** when `X_s` is
affine, the twist of a quasi-coherent module being quasi-coherent. -/
theorem isZero_hgroup_twist_nonvanishingPart_top
    (hU : IsAffineOpen (nonvanishingOpen L s)) (p : ℕ) (hp : 0 < p) (j : ℤ) :
    IsZero (Hgroup X.ringCatSheaf (nonvanishingPart X L s ⊤) p (twist X L F j)) := by
  rw [nonvanishingPart_top X L s]
  exact DCAG.Cohomology.TwistedLocalization.isZero_hgroup_twistedModule_of_isAffineOpen
    X L F (nonvanishingOpen L s) hU p hp j

/-- Restriction of any twisted class to `X ⊓ X_s` is zero when `X_s` is affine. -/
private theorem restrictTwist_eq_zero_of_isAffineOpen (hU : IsAffineOpen (nonvanishingOpen L s))
    (p : ℕ) (hp : 0 < p) (j : ℤ) (ξ : gradedPiece X L F p ⊤ j) :
    (ConcreteCategory.hom (restrictTwist X L s F p ⊤ j)) ξ = 0 := by
  have hsub : Subsingleton
      (Hgroup X.ringCatSheaf (nonvanishingPart X L s ⊤) p (twist X L F j) : Type u) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp
      (isZero_hgroup_twist_nonvanishingPart_top X L s F hU p hp j)
  exact Subsingleton.elim _ _

/-- **[Stacks, Tag 01XR] in the `mulPow` spelling.** On a quasi-compact quasi-separated scheme,
if the nonvanishing open `X_s` of a global section `s` of an invertible module `ℒ` is affine,
then every positive-degree cohomology class of a quasi-coherent module is killed by some power
of `s`.

The class is pushed into the degree-zero twist, where it restricts to zero on the affine
`X ⊓ X_s`; the injectivity half of [Stacks, Tag 09MR], read on numerators, then produces the
power, and `actPow_mulPow` telescopes the two multiplications into one. -/
theorem exists_mulPow_eq_zero_of_isAffineOpen_nonvanishingOpen [CompactSpace X]
    [QuasiSeparatedSpace X] (hU : IsAffineOpen (nonvanishingOpen L s)) (p : ℕ) (hp : 0 < p)
    (ξ : (Hgroup X.ringCatSheaf ⊤ p F : Type u)) :
    ∃ k : ℕ, mulPow X L s F p ⊤ k ξ = 0 := by
  obtain ⟨k, hk⟩ := (restrictNumerators_of_isCompact X L s F ⊤
    (by rw [Opens.coe_top]; exact isCompact_univ) p).1 0 (mulPow X L s F p ⊤ 0 ξ)
    (restrictTwist_eq_zero_of_isAffineOpen X L s F hU p hp _ _)
  -- `k + 0` reduces to `k`, so the telescoped exponent needs no transport.
  exact ⟨k, (actPow_mulPow X L s F p ⊤ k 0 ξ).symm.trans hk⟩

end DCAG.SheafOfModules

end
