/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/Complex/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.DeRhamCohomology.DeRham.Complex.RelativeDifferentialForms
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.MorphismsOfSchemes.Differentials.Etale
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change and étale localization for differential forms

A commutative square of schemes

```
X' → X
↓    ↓
S' → S
```

induces the canonical map `f^*Ω^n_{X/S} ⟶ Ω^n_{X'/S'}` on sheaves of relative differential
`n`-forms. **If the square is cartesian, or if its two horizontal arrows are étale, that map is
an isomorphism in every degree.**

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale`: the map is an
  isomorphism in every degree when the two horizontal arrows are étale.

## References

* [Stacks Project, Tag 0FL5](https://stacks.math.columbia.edu/tag/0FL5)
* [Stacks Project, Tag 0FLV](https://stacks.math.columbia.edu/tag/0FLV)
* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0)
* [Stacks Project, Tag 04BX](https://stacks.math.columbia.edu/tag/04BX)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X' X S' S : Scheme.{u}} (f : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S)

/-- In a commutative square of schemes whose two horizontal arrows `f : X' ⟶ X` and `g : S' ⟶ S`
are étale, the canonical map `f^*Ω^n_{X/S} ⟶ Ω^n_{X'/S'}` on relative differential forms is an
isomorphism in every degree. -/
@[stacks 0FLV "isomorphism on each exterior power"]
theorem isIso_relativeDifferentialFormsMap_of_etale (hcomm : f ≫ p = p' ≫ g)
    [Etale f] [Etale g] (n : ℤ) :
    IsIso (relativeDifferentialFormsMap f p p' g hcomm n) :=
  isIso_relativeDifferentialFormsMap f p p' g hcomm
    (isIso_relativeDifferentialsMap_of_etale f p p' g hcomm) n

end AlgebraicGeometry.Scheme.Hom

end
