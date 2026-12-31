/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/ShriekOfCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointPredicateSupplement
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ShriekTrianglesData
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic

/-!
# The upper shriek functor of a compactification

Let `S` be a Noetherian scheme, `f : X ⟶ Y` a morphism of schemes separated and of finite type over
`S`, and `j` a compactification of `X` over `Y`, with ambient scheme `X̄`.  With `ā` the right
adjoint of `R(X̄ ⟶ Y)_*`, the functor `f^!` of `j` is `j^* ∘ ā` on `D⁺_QCoh(𝒪_Y)`.

## Main definitions

* `DCAG.Duality.compactificationTwisted`: the functor `ā`.
* `DCAG.Duality.compactificationRestrict`: the functor `j^*`.
* `DCAG.Duality.compactificationUpperShriek`: the functor `f^!`.

## Main results

* `AlgebraicGeometry.CompactificationOf.quasiCompact_immersion_of_isNoetherian`: over a Noetherian
  base the open immersion of a compactification is quasi-compact.

## Implementation notes

The values of `f^!` are read in `D_QCoh(𝒪_X)`, in which `D⁺_QCoh(𝒪_X)` is a full subcategory.  That
they are bounded below is [Stacks, Tag 0A9I].

## References

* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.CompactificationOf

variable {S : Scheme.{u}} {X : Over S}

/-- The ambient scheme of a compactification over a locally Noetherian base is locally
Noetherian. -/
instance isLocallyNoetherian_space [IsLocallyNoetherian S] (j : CompactificationOf X) :
    IsLocallyNoetherian j.space :=
  LocallyOfFiniteType.isLocallyNoetherian j.toBase

/-- A scheme with a compactification over a Noetherian base has a Noetherian underlying space. -/
theorem noetherianSpace_interior [IsNoetherian S] (j : CompactificationOf X) :
    TopologicalSpace.NoetherianSpace X.left :=
  j.immersion.isOpenEmbedding.isInducing.noetherianSpace

/-- **The open immersion of a compactification over a Noetherian base is quasi-compact.** -/
instance quasiCompact_immersion_of_isNoetherian [IsNoetherian S] (j : CompactificationOf X) :
    QuasiCompact j.immersion :=
  have := j.noetherianSpace_interior
  inferInstance

end AlgebraicGeometry.CompactificationOf

namespace DCAG.Duality

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)

/-- **The twisted inverse image `ā`** of the structure morphism `X̄ ⟶ Y` of a compactification: the
right adjoint of its derived pushforward ([Stacks, Tag 0A9E]). -/
def compactificationTwisted (j : CompactificationOf (Over.mk f.left)) :
    quasiCoherentDerivedCategory Y.left ⥤ quasiCoherentDerivedCategory j.space :=
  letI := AlgebraicGeometry.isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward j.toBase
  twistedInverseImage j.toBase (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)

/-- **The restriction `j^*`** along the open immersion of a compactification. -/
abbrev compactificationRestrict (j : CompactificationOf (Over.mk f.left)) :
    quasiCoherentDerivedCategory j.space ⥤ quasiCoherentDerivedCategory X.left :=
  quasiCoherentDerivedPullback j.immersion
    (isQuasicoherent_homology_derivedPullback' j.immersion)

/-- The twisted inverse image `ā` of a compactification on `D⁺_QCoh(𝒪_Y)`. -/
abbrev compactificationTwistedPlus (j : CompactificationOf (Over.mk f.left)) :
    quasiCoherentDerivedCategoryPlusAtModel Y.left ⥤ quasiCoherentDerivedCategory j.space :=
  ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Y.left) ⋙ compactificationTwisted f j

/-- **The upper shriek functor `f^! = j^* ∘ ā` of a compactification** on `D⁺_QCoh(𝒪_Y)`, where `j`
is the open immersion and `ā` the right adjoint of the derived direct image along the proper
morphism `X̄ ⟶ Y` ([Stacks, Tag 0A9Y]). -/
def compactificationUpperShriek (j : CompactificationOf (Over.mk f.left)) :
    quasiCoherentDerivedCategoryPlusAtModel Y.left ⥤ quasiCoherentDerivedCategory X.left :=
  letI := AlgebraicGeometry.isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward j.toBase
  ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Y.left) ⋙
    schemeShriek f j

end DCAG.Duality

end
