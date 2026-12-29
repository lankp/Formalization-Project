/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Etale/Facts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EtaleFpqcLocalAtTarget
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.MorphismsOfSchemes.Unramified.FiberCriterion
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularSchemes
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace

/-!
# Permanence properties of étale morphisms

Étaleness of a morphism of schemes is detected by flatness together with étaleness of all
fibres, it is preserved by base change and by composition, and consequently by the formation of
fibre products and of products of morphisms.

## Implementation notes

The fibre of `f` over `s` is Mathlib's `AlgebraicGeometry.Scheme.Hom.fiber`, and "the fibre is
étale" means that its structure morphism
`AlgebraicGeometry.Scheme.Hom.fiberToSpecResidueField` to the spectrum of the residue field of
`s` is étale. That morphism is by definition a base change of `f`, which gives one direction of
the characterization outright; the other direction converts étaleness of a fibre into the
decomposition of a scheme étale over a field and feeds it to
`AlgebraicGeometry.etale_of_flat_of_fibers_finite_separable`.

Stability under base change and under composition are Mathlib instances, recorded here by
annotation rather than restated. Both halves of clause (6) are derived from them: the fibre
product of morphisms is `CategoryTheory.MorphismProperty.pullbackMap` for the étale property,
and the product of morphisms factors as two base changes along the projections of a product,
conjugated by the braiding.

## References

* [Stacks Project, Tag 03PC](https://stacks.math.columbia.edu/tag/03PC)
* [Stacks Project, Tag 02GM](https://stacks.math.columbia.edu/tag/02GM)
* [Stacks Project, Tag 02GN](https://stacks.math.columbia.edu/tag/02GN)
* [Stacks Project, Tag 02GO](https://stacks.math.columbia.edu/tag/02GO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Flatness and the fibres -/

add_to_stacks 03PC "flat_unramified_finite_presentation"
  AlgebraicGeometry.etale_iff_flat_and_locallyOfFinitePresentation_and_unramified

/-! ### Base change and composition -/

add_to_stacks 03PC "base_change" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_sga "1 I 4.6" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_sga "1 IX 1.3" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_sga "1 IX 4.2" "Étaleness of X₁' → S₁'" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_sga "3 VIB 10.1" "partial" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_sga "3 VIB 2.1.2" "partial" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_sga "3 VIIB 1.6.C" "special case" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_sga "4 VII 1.4" "partial" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_sga "4½ Arcata 2.1.3" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_ega "IV 17.3.3" "(iii), étale case" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_ega "IV 17.7.3" "(ii)" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_stacks 03PC "composition" AlgebraicGeometry.Etale.etale_comp
add_to_sga "1 I 4.6" AlgebraicGeometry.Etale.etale_comp
add_to_sga "1 V 3.3" "special case" AlgebraicGeometry.Etale.etale_comp
add_to_ega "IV 17.3.3" "(ii), étale case" AlgebraicGeometry.Etale.etale_comp
add_to_ega "IV 17.3.5" "étale clause" AlgebraicGeometry.Etale.etale_comp

/-! ### Reducedness and regularity of the source -/

add_to_stacks 03PC "reduced" AlgebraicGeometry.isReduced_of_etale

/-- **Stacks Project, Tag 03PC, part (8), the regular case.** The source of an étale morphism
with regular target is regular, an étale morphism being smooth. -/
@[stacks 03PC "regular"]
public theorem isRegular_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (hY : IsRegular Y) :
    IsRegular X :=
  isRegular_of_smooth f inferInstance hY

end AlgebraicGeometry
