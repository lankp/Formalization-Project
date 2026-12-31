/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/ShriekIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekRefinement
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.DerivedPullbackUnitLaws
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PastingOfMates
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import SchemeTheory.MoreOnFlatness.Compactification.DenseInterior

/-!
# Independence of the upper shriek functor from the compactification

Let `f : X ⟶ Y` be a morphism of schemes separated and of finite type over a Noetherian scheme.  The
functor `f^!` on `D⁺_QCoh(𝒪_Y)` does not depend on the compactification of `X` over `Y`, up to
canonical isomorphism ([Stacks, Tag 0AA0]). Two compactifications have a common refinement with
dense interior ([Stacks, Tag 0ATU]), and its two projections preserve the interior.

## Main definitions

* `DCAG.Duality.compactificationUpperShriekIso`: the canonical isomorphism `f^!_j ≅ f^!_k`.

## References

* [Stacks Project, Tag 0AA0](https://stacks.math.columbia.edu/tag/0AA0)
* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.CategoryOfCompactifications

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)

/-- The object of `AlgebraicGeometry.CategoryOfCompactifications` given by `f` and one
compactification: `X` is a quasi-compact open subscheme of a scheme proper over `Y`. Over a
Noetherian base the open immersion is quasi-compact. -/
abbrev compactificationSituation (j₀ : CompactificationOf (Over.mk f.left)) :
    CategoryOfCompactifications.{u} where
  S := Y.left
  X := Over.mk f.left
  isQuasiCompact := inferInstance
  isQuasiSeparated := inferInstance
  exists_quasiCompact_compactification := ⟨j₀, inferInstance⟩

/-- A morphism out of a compactification with dense interior preserves the interior:
[Stacks, Tag 0ATU], part (c). -/
theorem preservesInterior_of_dense {r j : CompactificationOf (Over.mk f.left)}
    (hr : HasDenseInterior (Over.mk f.left) r) (g : r ⟶ j) :
    CompactificationOf.PreservesInterior g :=
  CompactificationOf.preservesInterior_of_denseRange g hr.1.denseRange

/-- **[Stacks, Tag 0AA0]: the canonical isomorphism `f^!_j ≅ f^!_k`** of the upper shriek functors
of two compactifications, on `D⁺_QCoh(𝒪_Y)`.  It is `α_{g₁}⁻¹` followed by `α_{g₂}` for the two
projections `g₁`, `g₂` of the common refinement with dense interior. -/
@[stacks 0AA0]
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
