/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/NormalCone/Functoriality/AffineChartMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded

/-!
# Functoriality of the conormal algebra: affine charts and the chart-level map

A commutative square

```
Z  --i-->  X
|          |
f          g
v          v
Z' --i'--> X'
```

of schemes with `i` and `i'` immersions has affine charts: pairs of affine opens
`Spec R = U ⊆ X` and `Spec R' = U' ⊆ X'` with `g(U) ⊆ U'` on which `i` and `i'` restrict to
closed immersions, with kernel ideals `I ⊆ R` and `I' ⊆ R'`.  This file constructs these charts,
shows that they cover any open of `Z` (`conormalChart_cover`) and that two of them are refined by
a common family of charts (`conormalChartRefinement_cover`), and builds on each chart the map
`⨁ₙ (I')ⁿ/(I')ⁿ⁺¹ ⟶ ⨁ₙ Iⁿ/Iⁿ⁺¹` induced by `g^♯ : R' ⟶ R` (`chartConormalMap`), together with
its compatibility with restriction, products, the unit and scalars.

## Main results

* `AlgebraicGeometry.isClosedImmersion_resLE_of_le_coborderRange`: an immersion restricts to a
  closed immersion over any open inside the coborder of its range, which is what makes the
  affine charts available.

## References

* [Stacks Project, Tag 0634](https://stacks.math.columbia.edu/tag/0634)
* [Stacks Project, Tag 0633](https://stacks.math.columbia.edu/tag/0633)
* [Stacks Project, Tag 0630](https://stacks.math.columbia.edu/tag/0630)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace TopologicalSpace.Opens

universe u

namespace AlgebraicGeometry

/-- **An immersion restricts to a closed immersion over any open contained in the coborder of
its range.** -/
lemma isClosedImmersion_resLE_of_le_coborderRange {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (U : X.Opens) (hU : U ≤ i.coborderRange) :
    IsClosedImmersion (i.resLE U (i ⁻¹ᵁ U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  apply IsClosedImmersion.of_isPreimmersion
  rw [morphismRestrict_base]
  convert! (isClosed_preimage_val_coborder (s := Set.range i)).preimage
    (continuous_inclusion hU) using 1
  ext z
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.val, congrArg Subtype.val hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨w, by change i w ∈ U; rw [hw]; exact z.property⟩, Subtype.ext hw⟩

end AlgebraicGeometry

end
