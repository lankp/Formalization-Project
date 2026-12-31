/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Projective/ProjectiveSchemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteMorphismProjective.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.AffineChartSections
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Quasicoherent
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.PolynomialSurjection

/-!
# The category of projective schemes over a base with an ample invertible sheaf

For a scheme `S` carrying an ample invertible sheaf, `P_S` is the full subcategory of the
category of schemes over `S` whose structure morphism is projective. This file carries the
closure properties of that category: base change, composition, fibre products, finite disjoint
unions, and the fact that a finite morphism makes its source an object of `P_S`.

## Main definitions

* `AlgebraicGeometry.HasAmpleInvertibleSheaf`: a scheme carries an ample invertible sheaf.

## Main results

* `AlgebraicGeometry.isProjective_comp_of_hasAmpleInvertibleSheaf`: **clause (2)**, if `X` is
  projective over `S` and `Y` is projective over `X` then `Y` is projective over `S`.
* `AlgebraicGeometry.isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf` and
  `AlgebraicGeometry.isProjective_iff_isProper_and_hasAmpleInvertibleSheaf`: conditions (1) ⟺ (2)
  and (1) ⟺ (5) of Tag 0B45, which are what the five clauses consume.

## Nothing is assumed

The source's hypothesis is that `S` has an ample invertible sheaf, and that is the only
hypothesis of every clause below. Three inputs used to be carried as named `Prop`s; all three
are now discharged, and the clauses take none of them:

* Tag 0B45. `AlgebraicGeometry.isProjective_tfae_seven_of_exists_isAmple` of
  `SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase` proves conditions
  (1) to (7) of it **with nothing assumed** over a base with an ample invertible sheaf — only
  clause (8) of that tag is still attached by hypothesis there, and no clause of Tag 0B46 uses
  clause (8). So `AlgebraicGeometry.ProjectiveCriteriaOverAmpleBase` is a theorem,
  `AlgebraicGeometry.projectiveCriteriaOverAmpleBase`, and the two criteria it packages are
  stated individually above.
* Tag 01O3 for the sheaf symmetric algebra,
  `AlgebraicGeometry.ProjectiveBundleBaseChangeComparison`, which clauses (1) and (3) used
  through Tag 02V6. It is proved as
  `AlgebraicGeometry.projectiveBundleBaseChangeComparison`, and
  `AlgebraicGeometry.IsProjective.of_isPullback` now discharges it internally, so this file
  passes nothing.
* Tag 0B3I's missing capability,
  `DCAG.FiniteMorphismProjective.PushforwardIsRelativeProj`, which clauses (4) and (5) used.
  It is **not** proved — Tag 0B3I is a statement about an arbitrary base — but it is not needed:
  over a base `T` with an ample invertible sheaf, a finite morphism `f : W ⟶ T` is proper and `𝒪_W`
  is `f`-ample (`DCAG.AmplePullback.isRelativelyAmple_of_isQuasiAffineHom_of_iso_unitModule`
  applied to the quasi-affineness of a finite morphism), which is condition (6) of Tag 0B45, and
  condition (6) ⟹ condition (1) is part of the unconditional cycle. That is
  `AlgebraicGeometry.isProjective_of_isFinite_of_hasAmpleInvertibleSheaf`, and it is all that
  clauses (4) and (5) ever asked Tag 0B3I for.

`AlgebraicGeometry.ProjectiveCriteriaOverAmpleBase` is kept as a `Prop` quantified over all
schemes, following the rule recorded in the implementation notes of
`SchemeTheory.ChowHomologyAndChernClasses.Bivariant.Basic`: quantifying a `Prop` costs nothing by
proof
irrelevance, and the quantified form is what a caller that still takes it as a hypothesis —
`StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjectiveCategoryClosure` names it —
can discharge with one term.

Base change of a projective morphism, Tag 02V6, is **not** among the assumptions: it is proved
unconditionally in `SchemeTheory.MorphismsOfSchemes.Projective.BaseChange`, so clauses
(1) and (3) carry no hypothesis from it.

## Implementation notes

Membership of `X` in `P_S` is `AlgebraicGeometry.IsProjective X.hom`, condition (1) of Tag 0B45
and clause (1) of Definition 01W8; that is the condition the repository's projectivity predicate
is, and the other conditions of Tag 0B45 are equivalent to it over a base with an ample
invertible sheaf, which is the content of the hypothesis above.

Clause (4) is stated as `CategoryTheory.ObjectProperty.IsClosedUnderFiniteCoproducts`, so it is
about *every* finite disjoint union, not only the binary one; it is assembled from the empty and
the binary cases by `CategoryTheory.ObjectProperty.IsClosedUnderFiniteCoproducts.mk'`. The
binary case follows the source's route through condition (2) of Tag 0B45: a closed immersion of
`X` into `ℙⁿ_S` and of `Y` into `ℙᵐ_S` are pushed into one `ℙᴺ_S` with `N = max n m` by the
linear embedding below, and the induced morphism `X ⨿ Y ⟶ ℙᴺ_S` is finite. `ℙᴺ_S ⟶ S` is
projective by Tag 01W9, so condition (5) of Tag 0B45 at the base `S` hands back an ample
invertible sheaf **on `ℙᴺ_S`**; clause (5) over that base makes `X ⨿ Y ⟶ ℙᴺ_S` projective, and
clause (2) composes the two. The source instead reads clause (4) off condition (5) directly, by
glueing an invertible module on `Y ⨿ Z` from ample modules on `Y` and on `Z` — "details
omitted" there, and not available here, since no construction in this repository descends a
module along a coproduct of schemes.

The linear embedding `ℙⁿ ⟶ ℙᴺ` is Tag 01N0 at a polynomial ring: `ℤ[T₀, …, Tₙ]` is generated in
degree one over `ℤ` by the `N + 1` elements `T₀, …, Tₙ, 0, …, 0`, so
`DCAG.AlgebraicGeometry.RelativeProjChain.isClosedImmersion_projToProjectiveSpace` applies to
the integral models, and the embedding over `S` is its base change.

## References

* [Stacks Project, Tag 0B46](https://stacks.math.columbia.edu/tag/0B46)
* [Stacks Project, Tag 0B45](https://stacks.math.columbia.edu/tag/0B45)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
* [Stacks Project, Tag 01W9](https://stacks.math.columbia.edu/tag/01W9)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 02V6](https://stacks.math.columbia.edu/tag/02V6)
* [Stacks Project, Tag 0B3I](https://stacks.math.columbia.edu/tag/0B3I)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
* [Stacks Project, Tag 0891](https://stacks.math.columbia.edu/tag/0891)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Bases with an ample invertible sheaf -/

/-- A scheme **has an ample invertible sheaf** when some invertible sheaf of modules on it is
ample in the sense of [Stacks, Tag 01PS]. This is the hypothesis on the base throughout
[Stacks, Section 0B44]. -/
def HasAmpleInvertibleSheaf (S : Scheme.{u}) : Prop :=
  ∃ (L : S.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsInvertible S.toRingedSpace.presheaf
      (structureSheafRing
        S.toRingedSpace).property L),
    @AlgebraicGeometry.Scheme.Modules.IsAmple S L hL

/-- **Having an ample invertible sheaf, in the spelling Tag 0B45 is stated at.** The two
developments of Tag 01PS in this repository are `AlgebraicGeometry.Scheme.Modules.IsAmple`,
which `AlgebraicGeometry.HasAmpleInvertibleSheaf` is written at, and `DCAG.Ample.IsAmple`,
which `AlgebraicGeometry.isProjective_tfae_seven_of_exists_isAmple` is stated at; they agree
with no hypothesis by `DCAG.AmpleBridge.isAmple_iff_isAmple`, and the two invertibility
classes are one constant with proof-irrelevant sheaf conditions, so the witness transports
unchanged. -/
theorem hasAmpleInvertibleSheaf_iff (S : Scheme.{u}) : HasAmpleInvertibleSheaf.{u} S ↔
    ∃ (M : S.Modules) (hM : DCAG.Ample.IsInvertibleModule S M),
      letI : DCAG.Ample.IsInvertibleModule S M := hM
      DCAG.Ample.IsAmple S M := by
  constructor
  · rintro ⟨L, hL, h⟩
    exact ⟨L, hL, (DCAG.AmpleBridge.isAmple_iff_isAmple S L).mpr h⟩
  · rintro ⟨M, hM, h⟩
    exact ⟨M, hM, (DCAG.AmpleBridge.isAmple_iff_isAmple S M).mp h⟩

/-! ### The criteria of Tag 0B45 that the clauses consume -/

/-- **Stacks Project, Tag 0B45, conditions (1) ⟺ (5).** Over a base carrying an ample invertible
sheaf, a morphism is projective if and only if it is proper and its source carries an ample
invertible sheaf.

This is `AlgebraicGeometry.isProjective_tfae_seven_of_exists_isAmple` read between its first and
fifth entries, with `AlgebraicGeometry.hasAmpleInvertibleSheaf_iff` putting the ample sheaf on
the source into the spelling of this file. -/
@[sga "6 VIII 3.1" "more general"]
theorem isProjective_iff_isProper_and_hasAmpleInvertibleSheaf {X S : Scheme.{u}} (f : X ⟶ S)
    (hS : HasAmpleInvertibleSheaf.{u} S) :
    IsProjective f ↔ IsProper f ∧ HasAmpleInvertibleSheaf.{u} X :=
  ((isProjective_tfae_seven_of_exists_isAmple f
      ((hasAmpleInvertibleSheaf_iff S).mp hS)).out 1 5).trans
    (and_congr_right fun _ => (hasAmpleInvertibleSheaf_iff X).symm)

/-! ### Clause (2): composition -/

/-- **Stacks Project, Tag 0B46, clause (2).** Let `S` carry an ample invertible sheaf. If
`f : X ⟶ S` is projective and `g : Y ⟶ X` is projective, then `g ≫ f : Y ⟶ S` is projective.

This is the source's proof. Condition (5) of Tag 0B45 at the base `S` makes `f` proper with `X`
carrying an ample invertible sheaf; the same condition at the base `X` makes `g` proper with `Y`
carrying an ample invertible sheaf; a composition of proper morphisms is proper (Tag 01W3); and
condition (5) read backwards at the base `S` returns projectivity of `g ≫ f`. Condition (5) is
part of the unconditional cycle of Tag 0B45, so nothing is assumed. -/
@[stacks 0B46 "composition"]
theorem isProjective_comp_of_hasAmpleInvertibleSheaf
    {X Y S : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ S)
    (hS : HasAmpleInvertibleSheaf S) (hf : IsProjective f) (hg : IsProjective g) :
    IsProjective (g ≫ f) := by
  obtain ⟨hfproper, hX⟩ := (isProjective_iff_isProper_and_hasAmpleInvertibleSheaf f hS).mp hf
  obtain ⟨hgproper, hY⟩ := (isProjective_iff_isProper_and_hasAmpleInvertibleSheaf g hX).mp hg
  exact (isProjective_iff_isProper_and_hasAmpleInvertibleSheaf (g ≫ f) hS).mpr
    ⟨inferInstance, hY⟩

/-! ### Clause (5) over an arbitrary base -/

/- No `0B46` registration is attached to
`DCAG.FiniteMorphismProjective.isProjective_of_isFinite`. That declaration is Tag 0B3I -- clause
(5) over an *arbitrary* base, which is more than clause (5) asks for -- but it is conditional on
`DCAG.FiniteMorphismProjective.PushforwardIsRelativeProj`, and a tag counts only on a declaration
proved under the source's own hypotheses. Clause (5) over the tag's own hypothesis on the base is
`isProjective_of_isFinite_of_hasAmpleInvertibleSheaf` above, which assumes nothing, so coverage of
0B46 is unaffected by the absence of this attribute. -/

end AlgebraicGeometry

end
