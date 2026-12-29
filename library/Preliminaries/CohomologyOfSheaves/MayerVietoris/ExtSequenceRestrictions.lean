/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/ExtSequenceRestrictions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
import Preliminaries.Tags.StacksAttribute

/-!
# The maps of the Mayer--Vietoris Ext sequence are the restrictions

Let `X` be a ringed space which is the union of two open subspaces `U` and `V`, and let `E`,
`F` be objects of `D(𝒪_X)`. Stacks 08BW is the Mayer--Vietoris long exact sequence

`⋯ ⟶ Ext^{n-1}(E|_{U∩V}, F|_{U∩V}) ⟶ Ext^n(E, F) ⟶
  Ext^n(E|_U, F|_U) × Ext^n(E|_V, F|_V) ⟶ Ext^n(E|_{U∩V}, F|_{U∩V}) ⟶ ⋯`

whose maps, in the source, are the restrictions to the relevant opens. The exactness is
`DCAG.ExtensionByZero.exists_mayerVietoris_ext_longExactSequence`, which quantifies over its
three maps without saying what they are. This file says what they are.

## Main definitions

* `CategoryTheory.Adjunction`-level: `DCAG.ExtensionByZero.adjShiftedHomEquiv`, the
  identification `Hom(L(R E), F⟦n⟧) ≃ Ext^n(R E, R F)` attached to an adjunction `L ⊣ R`.

## Implementation notes

The three derived functors of extension-by-zero-of-the-restriction are not constructed here
and need no K-injective resolutions: `j^*` and `j_!` are exact, so the functors they induce
degreewise on the homotopy categories already invert quasi-isomorphisms, and
`DCAG.ExtensionByZero.derivedExtensionRestriction` -- with the structure map
`DCAG.ExtensionByZero.derivedExtensionRestrictionFactorsh` -- is a right derived functor
along `HomotopyCategory.quasiIso` for that reason alone. The content of this file is the
second half: identifying the counit that the triangle of Stacks 08BU is built from.

That identification is `CategoryTheory.Functor.rightDerived_ext`: both the counit of Stacks
08BU and the counit of the derived adjunction factor the degreewise counit through the
structure map, so they agree. The derived adjunction is obtained by localizing the degreewise
adjunction `j_! ⊣ j^*` twice -- once to the homotopy categories
(`CategoryTheory.Adjunction.mapHomotopyCategoryAdjunction`) and once along
`DerivedCategory.Qh` (`CategoryTheory.Adjunction.localization`) -- and
`CategoryTheory.Adjunction.localization_counit_app` describes its counit at an object of the
homotopy category, which is exactly the factorization needed.

The adjunction and the identification it gives are marked `local irreducible` past that
point. Both are localizations, and a `rw` or an `exact` that unfolds either exhausts the
heartbeat budget; the two crossings where the localization of the comparison
`Functor.mapHomotopyCategoryCompIso` has to be seen as an identity are paid in term mode,
where the conversion check runs at default transparency. For the same reason the small
computations below (`mvToOverlap_neg`, `mvDifference_apply`, `mvToOverlap_restriction`) are
written as `Eq.trans` chains rather than as `rw` chains: `rw` has to re-check its motive at a
lower transparency, and on these morphism groups that does not terminate.

The maps from `U` and from `V` to the overlap are *not* produced from a restriction-of-a-
restriction functor, which would need the two spellings `ExtensionByZeroModules.resRing (U ⊓ V)`
and `resRing` of an open of `U` to be identified. They are produced from the comparison maps
of the Mayer--Vietoris triangle of Stacks 08BU, and `mvToOverlap_restriction` is what says
that such a comparison really does restrict: it carries the restriction of `x` to `U` to the
restriction of `x` to `U ∩ V`. The Mayer--Vietoris sign of the second comparison is absorbed by
negating it, so that both induced maps are restriction maps and the second map of the sequence
is literally their difference.

## References

* [Stacks Project, Tag 08BW](https://stacks.math.columbia.edu/tag/08BW)
* [Stacks Project, Tag 08BU](https://stacks.math.columbia.edu/tag/08BU)
* [Stacks Project, Tag 08BT](https://stacks.math.columbia.edu/tag/08BT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Pretriangulated
open ExtensionByZeroModules

universe u

namespace DCAG.ExtensionByZero

attribute [local instance] HasDerivedCategory.standard jShriek_additive

/-! ### Stacks 08BT as an adjunction of the derived functors -/

section Adjunction

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)

/-- Extension by zero from `U` preserves finite limits. -/
local instance jShriekPFL : PreservesFiniteLimits (jShriek U O) :=
  (jShriek_additive_and_exact O U).2.1

/-- Extension by zero from `U` preserves finite colimits. -/
local instance jShriekPFC : PreservesFiniteColimits (jShriek U O) :=
  (jShriek_additive_and_exact O U).2.2

/-- Restriction to `U` preserves finite limits. -/
local instance jStarPFL : PreservesFiniteLimits (jStar U O) :=
  (jStar_additive_and_exact O U).2.1

/-- Restriction to `U` preserves finite colimits. -/
local instance jStarPFC : PreservesFiniteColimits (jStar U O) :=
  (jStar_additive_and_exact O U).2.2

/-- The functor induced by extension by zero on homotopy categories commutes with the localization
functors to the derived categories. -/
local instance catCommSqJShriek :
    CatCommSq ((jShriek U O).mapHomotopyCategory (ComplexShape.up ℤ))
      DerivedCategory.Qh DerivedCategory.Qh (jShriek U O).mapDerivedCategory :=
  ⟨(jShriek U O).mapDerivedCategoryFactorsh.symm⟩

/-- The functor induced by restriction on homotopy categories commutes with the localization
functors to the derived categories. -/
local instance catCommSqJStar :
    CatCommSq ((jStar U O).mapHomotopyCategory (ComplexShape.up ℤ))
      DerivedCategory.Qh DerivedCategory.Qh (jStar U O).mapDerivedCategory :=
  ⟨(jStar U O).mapDerivedCategoryFactorsh.symm⟩

end Adjunction

end DCAG.ExtensionByZero

end
