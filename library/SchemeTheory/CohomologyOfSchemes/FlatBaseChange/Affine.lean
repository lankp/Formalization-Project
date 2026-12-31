/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChange/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Degree-zero flat base change over an affine base

For a cartesian square

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

with `S` and `S'` affine, `g` flat and `f` quasi-compact and quasi-separated, and `F` a
quasi-coherent `𝒪_X`-module, [Stacks, Tag 02KH] part (1) in degree zero says that the
comparison morphism `DCAG.AlgebraicGeometry.FlatBaseChange.pushforwardBaseChange` is an
isomorphism

  `g^* f_* F ⟶ f'_* (g')^* F`.

This file proves that statement for `S = Spec A` and `S' = Spec B`.

## Main results

* `DCAG.AlgebraicGeometry.FlatBaseChange.isQuasicoherent_pushforward_of_qcqs`: the degree-zero
  direct image of a quasi-coherent module along a quasi-compact quasi-separated morphism is
  quasi-coherent ([Stacks, Tag 01XJ] in degree zero).

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.FlatBaseChange

/-! ### Quasi-coherence of the two sides -/

/-- **[Stacks, Tag 01XJ] in degree zero.** The direct image of a quasi-coherent module along a
quasi-compact, quasi-separated morphism of schemes is quasi-coherent. -/
theorem isQuasicoherent_pushforward_of_qcqs {Y Z : Scheme.{u}} (q : Y ⟶ Z) [QuasiCompact q]
    [QuasiSeparated q] (G : Y.Modules) [G.IsQuasicoherent] :
    ((Scheme.Modules.pushforward q).obj G).IsQuasicoherent :=
  (DCAG.AlgebraicGeometry.DerivedPushforward.isQuasicoherent_rightDerived_zero_iff q G).mp
    inferInstance

end DCAG.AlgebraicGeometry.FlatBaseChange

end
