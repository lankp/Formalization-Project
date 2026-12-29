/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/ShriekIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekRefinementBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekRefinementComparison
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Mathlib.CategoryTheory.Adjunction.Mates
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOnSites.DerivedPushforward.BaseChangeCompositionOnRingedTopoi
public import Preliminaries.Categories.Comma.Over.PullbackCoherence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import SchemeTheory.GroupoidSchemes.Stabilizer.Restriction
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.CategoryTheory.Localization.HomEquiv
public import SchemeTheory.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.Categories.Adjunction.UniqueComp
public import Preliminaries.CohomologyOnSites.DerivedPushforward.BaseChangePastingOnRingedTopoi
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.DerivedPullbackUnitLaws
public import Mathlib.CategoryTheory.Adjunction.Unique
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointPredicateSupplement
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekRefinementXi
public import SchemeTheory.MoreOnFlatness.Compactification.DenseInterior
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Independence of the upper shriek functor from the compactification

In the situation of [Stacks, Tag 0F42] — a Noetherian base `S` and the category
`AlgebraicGeometry.FTS S` of schemes separated and of finite type over `S` — let `f : X ⟶ Y` be a
morphism.  [Stacks, Tag 0A9Y] attaches to every compactification `j` of `X` over `Y` the functor

  `f^!_j = j^* ∘ ā : D⁺_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)`,

which is `DCAG.Duality.compactificationUpperShriek`, and [Stacks, Tag 0AA0] is the statement
that this functor is, up to canonical isomorphism, independent of `j`.  The source reads `f^!`
on `D⁺_QCoh(𝒪_Y)`, and so does this file; see *The bounded-below domain* below.

The comparison is the source's.  Two compactifications `j` and `k` have a common refinement `r`
with dense interior, by [Stacks, Tag 0ATU] parts (a) and (b); every morphism out of a
compactification with dense interior preserves the interior, by part (c); and an
interior-preserving morphism `g : r ⟶ j` carries the comparison
`DCAG.Duality.refinementIso` — the `α_g` of the source.  The comparison of `j` and `k` is
`α_{g₁}⁻¹ ≫ α_{g₂}` for the two projections of the common refinement.

That it does not depend on the common refinement used is, in this repository, a consequence of
[Stacks, Tag 0ATU] in a sharper form than the source's: there is **at most one** morphism out of a
compactification with dense interior
(`AlgebraicGeometry.CategoryOfCompactifications.hom_ext_of_hasDenseInterior`), so no choice is
being made among the morphisms, only among the refinements.

## Main definitions

All in the namespace `DCAG.Duality`.

* `compactificationSituation` — the standing data of [Stacks, Tag 0ATU] for the compactifications
  of `f`.
* `compactificationUpperShriekIso` — **the canonical comparison `f^!_j ≅ f^!_k`**.

## Main results

* `exists_denseRefinement`, `hom_ext_of_dense`, `preservesInterior_of_dense` — the three
  consequences of [Stacks, Tag 0ATU] that the construction uses.
* `compactificationUpperShriekIso_refl` — the comparison of a compactification with itself is
  the identity.
* `compactificationUpperShriekIso_eq`, `compactificationUpperShriekIso_eq_iso` — the comparison
  is `α_a⁻¹ ≫ α_b` for any compactification with dense interior mapping to both, and it **agrees
  with the source's `α_g`** whenever the two compactifications are joined by an
  interior-preserving morphism `g`.
* `compactificationUpperShriekIso_trans` — the comparisons of three compactifications are
  compatible.

## Implementation notes

*The bounded-below domain.*  `DCAG.Duality.compactificationUpperShriek` is read on
`D⁺_QCoh(𝒪_Y)`, exactly as [Stacks, Tag 0AA0] reads `f^!`. This is also what the source's proof
uses: the comparison `α_g` of an interior-preserving `g : j ⟶ k` needs the base change map of
[Stacks, Tag 0AA6] for the square of `g` to be invertible, and [Stacks, Tag 0A9P] gives that
through [Stacks, Tag 0A9N] part **(1)**, on `D⁺_QCoh(𝒪_{X̄₂})`. The functor `ā_k` carries
`D⁺_QCoh(𝒪_Y)` there by [Stacks, Tag 0A9I].

The *codomain* is left as `D_QCoh(𝒪_X)` rather than `D⁺_QCoh(𝒪_X)`. Since the inclusion of
`D⁺_QCoh(𝒪_X)` is fully faithful, an isomorphism of the functors into `D_QCoh(𝒪_X)` is the same
datum as an isomorphism of the functors into `D⁺_QCoh(𝒪_X)`, so no content is lost.

*Nothing is assumed.* The two inputs of the comparison `α_g` are instances:
[Stacks, Tag 0A9K] for the square of `g` is `DCAG.Duality.isIso_refinementXi`, and
[Stacks, Tag 0A9P] (2) for it — `G : X̄₁ ⟶ X̄₂` is proper and `X̄₂` is Noetherian — is
`DCAG.Duality.isIso_refinementBaseChangePlus`, which is
`DCAG.Duality.isIso_twistedInverseImageRestrictionMap_app_of_isProper` read through the base
change map of [Stacks, Tag 0AA6]
(`DCAG.Duality.isIso_twistedInverseImageBaseChangeMap_app_iff`) and composed with
[Stacks, Tag 0A9I] (`DCAG.Duality.isBoundedBelow_twistedInverseImage_obj`). Everything that
[Stacks, Tag 08D5], [Stacks, Tag 08DW] and [Stacks, Tag 0A9E] contribute is discharged over a
Noetherian base, and so is the whole of [Stacks, Tag 0ATU]. The compactifications themselves are
arguments, which is [Stacks, Tag 0F41].

*The agreement with the source's comparison.*  The canonical comparison is *constructed* from the
`α` of a dense common refinement, and it agrees with `α_g` for every interior-preserving
`g : j ⟶ k`, by `compactificationUpperShriekIso_eq_iso`. What that needs is the cocycle identity
`α_{g ≫ h} = α_g ≫ α_h`, which is `DCAG.Duality.refinementIso_comp` in
`StacksFrontier.AlgebraicGeometry.Duality.Compactification.ShriekRefinementComposition`,
together with the uniqueness of a morphism out of a compactification with dense interior: the
second projection of the common refinement of `j` and `k` is the first projection followed by
`g`.

## References

* [Stacks Project, Tag 0AA0](https://stacks.math.columbia.edu/tag/0AA0)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
* [Stacks Project, Tag 0A9P](https://stacks.math.columbia.edu/tag/0A9P)
* [Stacks Project, Tag 0A9N](https://stacks.math.columbia.edu/tag/0A9N)
* [Stacks Project, Tag 0A9R](https://stacks.math.columbia.edu/tag/0A9R)
* [Stacks Project, Tag 0B6G](https://stacks.math.columbia.edu/tag/0B6G)
* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks Project, Tag 09IM](https://stacks.math.columbia.edu/tag/09IM)
* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 0A9C](https://stacks.math.columbia.edu/tag/0A9C)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry.CategoryOfCompactifications

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)

/-! ### The consequences of Tag 0ATU that the comparison uses -/

/-- The standing data of [Stacks, Tag 0ATU] for the compactifications of `f`, witnessed by a
given compactification.  Over a Noetherian base the open immersion of any compactification is
quasi-compact, so one compactification supplies the whole structure. -/
abbrev compactificationSituation (j₀ : CompactificationOf (Over.mk f.left)) :
    CategoryOfCompactifications.{u} where
  S := Y.left
  X := Over.mk f.left
  isQuasiCompact := inferInstance
  isQuasiSeparated := inferInstance
  exists_quasiCompact_compactification := ⟨j₀, inferInstance⟩

/-- **[Stacks, Tag 0ATU] part (c): a morphism out of a compactification with dense interior
preserves the interior.** -/
theorem preservesInterior_of_dense {r j : CompactificationOf (Over.mk f.left)}
    (hr : HasDenseInterior (Over.mk f.left) r) (g : r ⟶ j) :
    CompactificationOf.PreservesInterior g :=
  CompactificationOf.preservesInterior_of_denseRange g hr.1.denseRange

/-! ### The canonical comparison -/

/-- **[Stacks, Tag 0AA0]: the canonical comparison of the upper shriek functors of two
compactifications.**  It is `α_{g₁}⁻¹ ≫ α_{g₂}` for the two projections of the common refinement
with dense interior of [Stacks, Tag 0ATU], as an isomorphism of functors out of
`D⁺_QCoh(𝒪_Y)`. -/
@[stacks 0AA0 "the canonical isomorphism f^!_j = f^!_k between the upper shriek functors \
  (DCAG.Duality.compactificationUpperShriek, which is DCAG.Duality.schemeShriek of DCAG \
  0A9Y, read on D^+_QCoh(O_Y) as in the source) of any two compactifications j, k of a morphism \
  f : X -> Y of FTS S over a Noetherian S: the source's alpha_{g_1}^{-1} then alpha_{g_2} for the \
  two projections of the common refinement with dense interior of DCAG 0ATU. Nothing is \
  carried: alpha_g needs DCAG 0A9K for the square of g, which is \
  DCAG.Duality.isIso_refinementXi, and DCAG 0A9P (2) for it (G proper, Xbar_2 Noetherian), \
  which is DCAG.Duality.isIso_refinementBaseChangePlus, both instances. Its value on the \
  diagonal is the identity (DCAG.Duality.compactificationUpperShriekIso_refl), it is \
  transitive (DCAG.Duality.compactificationUpperShriekIso_trans) and it is the source's \
  alpha_g for an interior-preserving g (DCAG.Duality.compactificationUpperShriekIso_eq_iso); \
  DCAG.Duality.exists_coherent_compactificationUpperShriekIso collects these. The \
  compactifications are arguments; that one exists is DCAG 0F41"]
def compactificationUpperShriekIso (j k : CompactificationOf (Over.mk f.left)) :
    compactificationUpperShriek f j ≅ compactificationUpperShriek f k :=
  (refinementIso f (commonRefinementFst (compactificationSituation f j) j k)
      (preservesInterior_of_dense f
        (hasDenseInterior_commonRefinement (compactificationSituation f j) j k) _)).symm ≪≫
    refinementIso f (commonRefinementSnd (compactificationSituation f j) j k)
      (preservesInterior_of_dense f
        (hasDenseInterior_commonRefinement (compactificationSituation f j) j k) _)

end DCAG.Duality

end
