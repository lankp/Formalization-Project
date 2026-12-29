/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/BaseChangeProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMapAsMap

/-!
# `Rg_*` of the derived base change map is a projection-formula map

For a commutative square of ringed spaces

```
X' --g'--> X
|          |
f'         f
v          v
S' --g-->  S
```

the derived base change map of [Stacks, Tag 08HY] is a morphism
`Lg^*(Rf_*K) ⟶ Rf'_*(L(g')^*K)`.  Applying `Rg_*` to it gives a morphism

`Rg_*Lg^*(Rf_*K) ⟶ Rg_*Rf'_*(L(g')^*K)`,

and this file identifies it: it is the projection-formula morphism of the adjunction
`Lf^* ⊣ Rf_*` attached to the canonical comparison

`Lf^* ⋙ (Rg_*Lg^*) ⟶ (Rg'_*L(g')^*) ⋙ Lf^*`,

followed by the conjugate isomorphism `Rf_*Rg'_* ≅ Rg_*Rf'_*` of the two iterated derived
pushforwards.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_eq_baseChangeMap` — the derived
  base change map is the base change map of its square of adjunctions.

## References

* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 08I9](https://stacks.math.columbia.edu/tag/08I9)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction DCAG.DerivedPullback.Composition
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward
  derivedAdjunction)

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

noncomputable section

variable {X' X S' S : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)

/-- The derived base change map of [Stacks, Tag 08HY] is the base change map of its square of
adjunctions `Lf^* ⊣ Rf_*` and `L(f')^* ⊣ Rf'_*`, formed with the comparison of the two iterated
derived pullbacks around the square. -/
alias derivedBaseChangeMap_eq_baseChangeMap := derivedBaseChangeMap_eq_map

end

end DCAG.Cohomology.DerivedBaseChange

end
