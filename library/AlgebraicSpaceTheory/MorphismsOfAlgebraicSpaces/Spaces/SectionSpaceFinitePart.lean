/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionSpaceFinitePart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSquares
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.AlgebraicSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SectionOpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.Logic.Small.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae

/-!
# The space of sections as a locus in the finite part

Let `Z ⟶ U` be a finite morphism of the big fppf site of `U` and let `w : W ⟶ h_Z` be a
morphism of presheaves on that site with `W` an algebraic space and `w` étale. A section of
`W_T ⟶ Z_T` over a test object `T / U` is a morphism `σ : T × Z ⟶ W` over `Z`; such a `σ` is a
section of the base change `T ×_U W ⟶ T × Z` of `w`, hence an open immersion, and its image is
an open subspace of `T ×_U W` isomorphic to `T × Z` and therefore finite over `T`. So every
section determines a pair of Stacks 04PC for the structure morphism `W ⟶ U`, that is a section
of the finite part `(W/U)_fin`.

This file carries out that construction and records its two properties: the pair attached to a
restricted section is the base change of the pair attached to the section, and a section is
determined by its pair.

## Main results

* `AlgebraicGeometry.Space.isEtale_of_isPullback_of_isAlgebraicSpace`: étaleness of a morphism
  of algebraic spaces passes to its base change along an arbitrary morphism of presheaves.

## Implementation notes

The target of the structure morphism `W ⟶ U` is the terminal presheaf rather than the presheaf
represented by the final object `U / U` of the site, so that the structure morphism is literally
`CategoryTheory.Limits.terminal.from` and the ambient fibre product of a pair is literally
`CategoryTheory.Limits.pullback (terminal.from _) (terminal.from _)`. The terminal presheaf is
an algebraic space by `AlgebraicGeometry.Space.isAlgebraicSpace_terminal`.

The finiteness of `Z ⟶ U` is used only through finiteness of the projection `T × Z ⟶ T`, and no
flatness or local freeness of it is needed here.

## References

* [Stacks Project, Tag 03KP](https://stacks.math.columbia.edu/tag/03KP)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 03ZS](https://stacks.math.columbia.edu/tag/03ZS)
* [Stacks Project, Tag 04PC](https://stacks.math.columbia.edu/tag/04PC)
* [Stacks Project, Tag 05XR](https://stacks.math.columbia.edu/tag/05XR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### Base change of étaleness along an arbitrary morphism -/

/-- **Étaleness passes to a base change along an arbitrary morphism of presheaves.** Étaleness
of morphisms of schemes is stable under base change and composition, holds for the étale
morphisms and descends along a surjective étale morphism of sources, so the every-étale-chart
form of étaleness is inherited by an arbitrary base change. -/
theorem isEtale_of_isPullback_of_isAlgebraicSpace (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {A C D E : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {a : A ⟶ C} {b : A ⟶ D} {g : C ⟶ E} {f : D ⟶ E} (sq : IsPullback a b g f)
    (hA : IsAlgebraicSpace B S hS A) (hC : IsAlgebraicSpace B S hS C)
    (hD : IsAlgebraicSpace B S hS D) (hE : IsAlgebraicSpace B S hS E)
    (hf : IsEtale B S hS f) : IsEtale B S hS a :=
  (isEtale_iff_holdsOnEveryEtaleChart B S hS hA hC a).2
    (holdsOnEveryEtaleChart_of_isPullback_of_descent B S hS
      AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
      ⟨fun f g hf hg => by have := hf; have := hg; infer_instance⟩ (fun _ hi => hi)
      (fun α k hα hαet h => by
        have := hα
        have := hαet
        have := h
        exact DCAG.Etale.etale_of_comp_surjective_etale α k)
      sq hD hE ((isEtale_iff_holdsOnEveryEtaleChart B S hS hD hE f).1 hf))

/-! ### The terminal algebraic space and the structure morphisms -/

variable (B : BigFppfSite.{u}) (U : Scheme.{u}) (hU : B.Contains U)

/-- Pullbacks of presheaves on `BigFppfOver B U hU`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_SectionSpaceFinitePart :
    HasPullbacks ((BigFppfOver B U hU)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_SectionSpaceFinitePart
    {X Y Z : (BigFppfOver B U hU)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf_SectionSpaceFinitePart B U hU).has_limit _

end AlgebraicGeometry.Space

end
