/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtExteriorLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.RegularSequence.KoszulAugmentation

/-!
# The augmentation of the Koszul complex of a morphism into the structure sheaf

## Main results

* `DCAG.RegularSequence.quasiIso_koszulChainData_augmentation`: the augmentation of the chain datum
  `DCAG.RegularSequence.koszulChainData` is a quasi-isomorphism if
  `DCAG.RegularSequence.koszulAugmentation` is one.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.RegularSequence

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}]
  {r : ℕ}
  (φ : koszulFreeSheaf Osharp r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp))

omit [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}] in
/-- The augmentation of `DCAG.RegularSequence.koszulChainData` is a quasi-isomorphism if
`DCAG.RegularSequence.koszulAugmentation` is one. -/
theorem quasiIso_koszulChainData_augmentation (h : QuasiIso (koszulAugmentation φ)) :
    QuasiIso (koszulChainData φ).augmentation :=
  h

end DCAG.RegularSequence
